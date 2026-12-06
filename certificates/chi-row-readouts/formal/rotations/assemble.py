"""Assemble the native ChiBoolean.exact artifact and the two rotation sections."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXPECTED = "a124fb683c3c8ba28327b8c953e077691646a3ffc43ac37b5f0b514b7e0b4c71"


def assemble():
    raw = (HERE / "native-source.json").read_bytes()
    if sha256(raw).hexdigest() != EXPECTED:
        raise ValueError("Native ChiBoolean.exact artifact digest differs")
    artifact = json.loads(raw)
    if artifact["version"] != 2 or artifact["theorem"] != "ChiBoolean.exact" or artifact["dependencies"]:
        raise ValueError("Wrong native theorem or dependency schema")
    imports = "\n".join(f"import {module}" for module in artifact["imports"])
    parts = [imports, artifact["source"].strip()]
    for name, expected in (("Rotation", "import BooleanProgram"), ("Orbit", "import Rotation")):
        lines = (HERE / f"{name}.lean").read_text(encoding="utf8").splitlines()
        if lines[0] != expected:
            raise ValueError(f"Wrong leading import in {name}.lean")
        parts.append("\n".join(lines[1:]).strip())
    return ("\n\n".join(parts) + "\n").encode()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", type=Path)
    args = parser.parse_args()
    args.target.write_bytes(assemble())
