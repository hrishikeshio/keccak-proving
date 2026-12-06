"""Prepare portable Lean modules against the pinned exact-hyperplane proof sources."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
SHARED_MODULES = {
    "Orbit", "Rotation", "Exact31", "HyperplaneLower", "BooleanProgram",
    "Circuit", "Hyperplane", "AllHyperplaneUpper",
}


def copy_module(src, out):
    lines = []
    imports = set()
    for line in src.read_text(encoding="utf8").splitlines():
        if line.startswith("import "):
            module = line.removeprefix("import ")
            line = "import Shared" if module in SHARED_MODULES else line
            if line in imports:
                continue
            imports.add(line)
        lines.append(line)
    (out/src.name).write_bytes(("\n".join(lines)+"\n").encode())


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out",type=Path)
    parser.add_argument("--formal-root",type=Path,default=HERE.parent)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(exist_ok=True,parents=True)
    formal = args.formal_root.resolve()
    subprocess.run([sys.executable,"-B",str(formal/"exact31/assemble.py"),str(out/"Shared.lean")],check=True)
    digest = sha256((out/"Shared.lean").read_bytes()).hexdigest()
    if digest != "83b5fd3363ecc5e1ee34b60a6186a8d6d7aabcb0ea8eb28993a5327dd4810ec1":
        raise ValueError("The pinned exact-31 source differs")
    for module in ["CatalogueData","Catalogue"]:
        copy_module(formal/f"upper/{module}.lean",out)
    for src in sorted((HERE/"src").glob("*.lean")):
        copy_module(src,out)
