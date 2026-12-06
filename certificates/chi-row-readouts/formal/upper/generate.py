"""Build linear-factor certificates for each χ5 output subspace."""
import argparse
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from verify import all_decomposables, bits, extension_witness, make_basis, qencode, EDGES, VARIABLES, verify_witness

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--check", action="store_true", help="verify tables without rewriting")
args = parser.parse_args()


def emit(name, lines):
    path = HERE / name
    data = "\n".join(lines).encode("utf8")
    if args.check:
        if path.read_bytes() != data:
            raise ValueError(f"Generated table differs: {name}")
    else:
        path.write_bytes(data)


wedges=all_decomposables()
lin=lambda p: sum(1<<i for i,v in enumerate(VARIABLES) if p&v)
receipt=json.loads((HERE.parents[1]/"receipt.json").read_text())


def gates_for(space,item):
    dimension=item["dimension"]
    cheap=[]
    for v in bits(space):
        q=qencode(sum(EDGES[i] for i in bits(v)))
        if q in wedges:
            u,w=wedges[q]
            cheap.append((q,u,w))
    basis={}
    gates=[]
    for v,u,w in cheap:
        new=make_basis([*basis.values(),v])
        if len(new)>len(basis):
            gates.append((u,w))
            basis=new
    if len(gates)!=dimension:
        gates=extension_witness(space,dimension,wedges)
    assert len(gates)==item["and_count"]
    verify_witness(space,gates)
    return [(lin(a),lin(b)) for a,b in gates]


def lean_gates(gates):
    return "["+",".join(f"({u},{v})" for u,v in gates)+"]"


normals=[]
for n in range(1,32):
    space=sum(1<<v for v in range(32) if (n&v).bit_count()%2==0)
    normals.append(gates_for(space,receipt["witnesses"][f"{space:08x}"]))

lines=["import Circuit","", "namespace ChiReadoutUpper","",
       "def hyperGates : Nat → List Gate"]
lines.extend(f"  | {i} => {lean_gates(gs)}" for i,gs in enumerate(normals,1))
lines+=["  | _ => []","","end ChiReadoutUpper",""]
emit("HyperData.lean", lines)

lines=["import Circuit","", "namespace ChiReadoutUpper","",
       "structure Row where", "  space : BitVec 32", "  gates : List Gate","",
       "def catalogue : List Row := ["]
for key,w in sorted(receipt["witnesses"].items(),key=lambda kv:(kv[1]["dimension"],kv[0])):
    gs=gates_for(int(key,16),w)
    lines.append(f"  ⟨0x{key}, {lean_gates(gs)}⟩,")
lines[-1]=lines[-1].rstrip(",")
lines+=["]","","end ChiReadoutUpper",""]
emit("CatalogueData.lean", lines)
