"""Generate small independent Lean modules for the 256 lower-bound certificates."""
import json
from pathlib import Path

here = Path(__file__).resolve().parent
import sys
rows = json.loads(Path(sys.argv[1]).read_bytes())
out = Path(sys.argv[2])
out.mkdir(exist_ok=True)


def seq(values):
    return "[" + ", ".join(map(str,values)) + "]"


def literal(r):
    extra = [f"({a}, {b})" for a,b in r["extra"]]
    return (f"{{ normal := {r['normal']}, rows := !{seq(r['rows'])}, inverse := !{seq(r['inverse'])},\n"
            f"    basis := {seq(r['basis'])}, extra := {seq(extra)}, selectors := {seq(r['selectors'])} }}")


for start in range(0,len(rows),8):
    batch = rows[start:start+8]
    code = ["import FiniteBridge", "", "namespace ChiPacked", "", "open ChiFiniteBridge", ""]
    for r in batch:
        name = "row_" + r["key"]
        code += [f"def {name} : PackedRow :=", "  " + literal(r), "",
                 "set_option maxHeartbeats 0 in", "set_option maxRecDepth 65536 in",
                 f"theorem {name}_passed : check {name} = true := by decide +kernel", ""]
    code += ["end ChiPacked", ""]
    (out / f"Packed{start//8:02}.lean").write_bytes("\n".join(code).encode())
print(f"Generated {len(rows)} typed rows and their check propositions in 32 modules")
