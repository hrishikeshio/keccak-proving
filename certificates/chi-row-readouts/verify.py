"""Independent ANF replay for all output subspaces of the five-bit chi row.

An ANF is a 32-bit integer indexed by input-variable subsets (including the
empty subset). A target subspace is a 32-bit set of five-edge coefficient
vectors. No truth-table gate transition is used.
"""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import argparse
import hashlib
import json
import time

N = 5
VARIABLES = [1 << (1 << x) for x in range(N)]
EDGE_SUBSETS = [(1 << ((x+1)%N)) | (1 << ((x+2)%N)) for x in range(N)]
EDGES = [1 << s for s in EDGE_SUBSETS]
AFFINE = 1 | sum(VARIABLES)
WEDGE = sum(EDGES)
QUADRATICS = [1 << ((1 << i) | (1 << j)) for i,j in combinations(range(N),2)]


def bits(value):
    while value:
        lo = value & -value
        yield lo.bit_length()-1
        value ^= lo


def mul(a,b):
    result = 0
    for i in bits(a):
        for j in bits(b):
            result ^= 1 << (i | j)
    return result


def evaluate(a, x):
    return (sum(1 for s in bits(a) if (s & x)==s) & 1)


def eval_linear(mask, coordinates):
    return (mask & coordinates).bit_count() & 1


def products():
    """All dimension-tight transitions, including nonlinear reuse.

    A numerical key stores the small prerequisite edge subspace, not
    the original basis or its order. Retain witnesses as pairs of ANFs.
    """
    base = VARIABLES + EDGES
    polynomials = [0]
    for p in base:
        polynomials += [q ^ p for q in polynomials]
    edge_encode = {a: i for i,a in enumerate(polynomials[::32])}
    transitions = {}
    for i,a in enumerate(polynomials):
        cols = [mul(a,b) for b in base]
        values = [0]
        for c in cols:
            values += [v ^ c for v in values]
        u = i >> 5
        for j in range(i,len(values)):
            nonlinear = values[j] & ~AFFINE
            if not nonlinear or nonlinear & ~WEDGE:
                continue
            v = j >> 5
            w = edge_encode[nonlinear]
            prerequisite = (1<<0)|(1<<u)|(1<<v)|(1<<(u^v))
            if prerequisite >> w & 1:
                continue
            transitions.setdefault((prerequisite,w),(a,polynomials[j]))
    return transitions


def extend(space,w):
    return space | sum(1<<(u^w) for u in bits(space))


def subspaces():
    sizes = [{1}]
    for _ in range(N):
        sizes.append({extend(s,w) for s in sizes[-1] for w in range(1,32)
                      if not (s >> w & 1)})
    return sizes


def tight(transitions):
    """Dynamic programming over canonical GF(2) subspaces."""
    reach = {1: []}
    levels = [{1}]
    for d in range(N):
        nxt = set()
        for source in sorted(levels[-1]):
            for (needs,w),(l,r) in transitions.items():
                if needs & ~source or source >> w & 1:
                    continue
                target = extend(source,w)
                nxt.add(target)
                reach.setdefault(target,reach[source]+[(l,r)])
        levels.append(nxt)
    return reach, levels


def qencode(poly):
    return sum(1<<i for i,p in enumerate(QUADRATICS) if poly & p)


def all_decomposables():
    return {qencode(mul(a,b)): (a,b)
            for a,b in combinations([sum(VARIABLES[i] for i in bits(v)) for v in range(1,32)],2)}


def make_basis(rows):
    basis={}
    for x in rows:
        while x:
            i=x.bit_length()-1
            if i not in basis:
                basis[i]=x
                break
            x ^= basis[i]
    return basis


def reduce_by(x,basis):
    for i,row in sorted(basis.items(),reverse=True):
        if x >> i & 1:
            x ^= row
    return x


def extension_witness(space,depth,wedges):
    wbase=make_basis(qencode(sum(EDGES[i] for i in bits(v))) for v in bits(space))
    eligible=defaultdict(list)
    contained=[]
    for x in sorted(wedges):
        image=reduce_by(x,wbase)
        if image:
            eligible[image].append(x)
        else:
            contained.append(x)
    for image,extra in sorted(eligible.items()):
        chosen=[]
        basis={}
        for x in contained+extra:
            pivot=reduce_by(x,basis)
            if pivot:
                chosen.append(x)
                basis[pivot.bit_length()-1]=pivot
        if len(chosen)==depth+1:
            assert all(reduce_by(v,basis)==0 for v in wbase.values())
            return [wedges[v] for v in chosen]
    raise AssertionError(f"no upper circuit for {space:08x}")


def verify_witness(space,gates):
    available=make_basis(VARIABLES+[1])
    for left,right in gates:
        assert reduce_by(left,available)==reduce_by(right,available)==0
        actual=mul(left,right)
        assert all(evaluate(actual,x)==(evaluate(left,x)&evaluate(right,x)) for x in range(32))
        res=reduce_by(actual,available)
        if res:
            available[res.bit_length()-1]=res
    for v in bits(space):
        form=sum(EDGES[i] for i in bits(v))
        assert reduce_by(form,available)==0


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--receipt",type=Path)
    a=p.parse_args()
    start=time.perf_counter()
    trans=products()
    reachable,levels=tight(trans)
    universe=subspaces()
    assert [len(x) for x in universe]==[1,31,155,155,31,1]
    assert [len(x) for x in levels]==[1,10,35,50,21,1]
    wedge=all_decomposables()
    assert len(wedge)==155
    witnesses={}
    census={}
    for depth,targets in enumerate(universe):
        counts=Counter()
        exact=levels[depth]
        assert exact<=targets
        for space in sorted(targets):
            gates=reachable.get(space)
            if gates is None:
                gates=extension_witness(space,depth,wedge)
            verify_witness(space,gates)
            counts[len(gates)]+=1
            witnesses[f"{space:08x}"]={"dimension":depth,"and_count":len(gates),"gates":gates}
        census[str(depth)] = dict(sorted(counts.items()))
        print(f"dimension {depth}: {dict(sorted(counts.items()))}")
    payload=json.dumps(witnesses,sort_keys=True,separators=(",",":")).encode()
    print("dimension-tight transition kinds",len(trans))
    print("witness catalog SHA-256",hashlib.sha256(payload).hexdigest())
    elapsed=round(time.perf_counter()-start,3)
    print("elapsed seconds",elapsed)
    if a.receipt:
        report={"result":"pass","distribution":census,"elapsed_seconds":elapsed,
                "transition_kinds":len(trans),"witness_catalog_sha256":hashlib.sha256(payload).hexdigest(),
                "script_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                "witnesses":witnesses}
        a.receipt.write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
