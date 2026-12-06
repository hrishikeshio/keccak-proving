"""Assemble a self-contained Lean module from the frozen proof sources."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCES = HERE / "sources"
NATIVE_SHA256 = "a124fb683c3c8ba28327b8c953e077691646a3ffc43ac37b5f0b514b7e0b4c71"
MODULES = (
    "Rotation", "Orbit", "Numeric", "Logic", "Functional", "Geometry11",
    "SecondCost", "SecondOrbit", "Circuit", "HyperData", "Hyperplane",
    "AllHyperplaneUpper", "HyperplaneLower", "Exact31",
)


def assemble():
    raw = (SOURCES / "native-source.json").read_bytes()
    if sha256(raw).hexdigest() != NATIVE_SHA256:
        raise ValueError("Native proof artifact digest differs")
    artifact = json.loads(raw)
    if artifact["version"] != 2 or artifact["theorem"] != "ChiBoolean.exact" or artifact["dependencies"]:
        raise ValueError("Unexpected native artifact metadata")
    imports = dict.fromkeys(artifact["imports"])
    sections = [artifact["source"].strip()]
    seen = {"BooleanProgram"}
    for module in MODULES:
        folder = HERE if module == "Exact31" else SOURCES
        lines = (folder / f"{module}.lean").read_text(encoding="utf8").splitlines()
        declarations = []
        for line in lines:
            if line.startswith("import "):
                dependency = line.removeprefix("import ")
                if dependency.startswith("Mathlib."):
                    imports[dependency] = None
                elif dependency not in seen:
                    raise ValueError(f"Unknown or out-of-order import {dependency} in {module}")
            else:
                declarations.append(line)
        sections.append("\n".join(declarations).strip())
        seen.add(module)
    header = "\n".join(f"import {module}" for module in imports)
    return ("\n\n".join([header, *sections]) + "\n").encode()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", type=Path)
    args = parser.parse_args()
    args.target.write_bytes(assemble())
