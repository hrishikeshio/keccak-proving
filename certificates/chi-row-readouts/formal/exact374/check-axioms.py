"""Reject unexpected axioms in the compiler's single-line or wrapped reports."""
import re
import sys
from pathlib import Path

allowed = {"propext","Classical.choice","Quot.sound"}
log = Path(sys.argv[1]).read_text(encoding="utf8")
if "sorryAx" in log or "declaration uses 'sorry'" in log:
    raise SystemExit("A declaration contains an unfinished proof")
for name,axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log):
    names = {x.strip() for x in axioms.split(",") if x.strip()}
    if names-allowed:
        raise SystemExit(f"{name} uses additional axioms {sorted(names-allowed)}")
