# Joint readout costs for the five-bit Keccak χ row

This certificate gives the minimum number of binary AND gates for every space of simultaneous linear readouts of one five-bit χ row. Inputs are arbitrary. XOR, constants and affine readouts are free. Gate operands may use any earlier gates. Contribution by Hrishikesh Huilgolkar (@hrishikeshio), with AI assistance.

| Output dimension | Spaces at each minimum cost |
| ---: | --- |
| 0 | 1 at cost 0 |
| 1 | 10 at cost 1, 21 at cost 2 |
| 2 | 35 at cost 2, 120 at cost 3 |
| 3 | 50 at cost 3, 105 at cost 4 |
| 4 | 21 at cost 4, 10 at cost 5 |
| 5 | 1 at cost 5 |

A subspace of dimension d costs d if the single-coordinate masks and adjacent-pair masks it contains span it. Otherwise it costs d+1. Every minimum has a circuit whose ANDs depend only on linear input forms, so those ANDs can run in parallel. For a dimension-four space, the cost is four exactly when its nonzero normal mask has connected support on the five-cycle, including the full cycle. Otherwise the cost is five. The classification is for a single row. Applying independent row circuits gives upper bounds for chosen readouts on multiple rows.

Lean also proves that simultaneously returning output bits 1, 3, 4 and the XOR of bits 0 and 2 requires exactly five AND gates. Its lower bound follows from a symbolic multiplication identity and permits arbitrary reuse of earlier gates. A second Lean development checks explicit single-layer constructions for all 374 catalogue entries and gives the upper bounds for every four-dimensional output space. [Five-gate lower bound and construction](formal/README.md) · [Constructive catalogue](formal/upper/README.md) · [Full written classification](classification.md)

## Reproduce

Use Python 3.10 or later with the standard library. From this directory, the commands regenerate both certificates in a temporary directory and compare them with the committed versions. The independent receipt records elapsed time, so that one field is excluded from the equality check.

```sh
set -e
out=$(mktemp -d)
python3 -B verify.py --receipt "$out/receipt.json"
python3 -B classify.py --catalog "$out/circuits.json" --compare "$out/receipt.json"
python3 - "$out" <<'PY'
import json
import sys
from pathlib import Path

out = Path(sys.argv[1])
def read(path):
    return json.loads(path.read_bytes())

assert read(Path('circuits.json')) == read(out / 'circuits.json')
stored = read(Path('receipt.json'))
actual = read(out / 'receipt.json')
for report in (stored, actual):
    del report['elapsed_seconds']
assert stored == actual
print('Both regenerated catalogs match the committed evidence.')
PY
rm -f "$out/receipt.json" "$out/circuits.json"
rmdir "$out"
```

The expected SHA-256 of the canonical 374-entry cost map is `fb2676e36ca906548d5cfdddf1d4cec85014e6ff2cddb12c9cebb65418332d76`. The independent ANF verifier checks 40 distinct gate transition kinds. Its witness-catalog digest is `f098411e0859f62f789386e8e9de927739dc5dd7c186c76edf4af4852e7df3ba`.

The primary verifier `classify.py` computes gate products as bitwise ANDs of 32-entry truth tables. The independent `verify.py` multiplies Boolean algebraic normal forms by taking unions of variable subsets, XORs coefficients for repeated monomials, and evaluates each witness gate on all 32 inputs. For both methods, a target of dimension d costs at least d because each AND adds at most one dimension modulo affine functions. At equality, all gate classes must lie in the target. Exhausting the gate-prefix spaces within that target therefore excludes a d-gate circuit even with nested ANDs. The catalogues supply matching circuits.

## Coordinates and reading the witnesses

Index the inputs x₀,…,x₄ modulo five. The FIPS 202 χ coordinate i has quadratic part qᵢ=xᵢ₊₁xᵢ₊₂, and differs from qᵢ by xᵢ+xᵢ₊₂. Output mask bit i selects coordinate i. For each space, the eight-digit hexadecimal key represents a bitset with bit u set exactly when output mask u belongs to the space, including mask zero.

In `circuits.json` each gate is a pair of five-bit linear input masks, in x-coordinate order. In `receipt.json` each gate is a pair of encoded ANFs, with bit s selecting the monomial with variable-subset mask s. The empty subset selects the constant. Affine readouts can be recovered by expressing each target's nonlinear part in the span of the gate classes and then restoring its affine part. [FIPS 202, §3.2.4](https://csrc.nist.gov/pubs/fips/202/final)

For example, the plane keyed by `00008421` consists of output masks 0, 5, 10 and 15. Its three nonzero masks each cost two individually but the plane costs three jointly. Let yᵢ=xᵢ₊₁ and compute a=y₁(y₀+y₂), b=y₂(y₁+y₃) and c=y₃(y₂+y₄). Then a+b=q₀+q₂ and b+c=q₁+q₃. This gives the two basis readouts up to their affine corrections. The plane contains no rank-two quadratic class, so a circuit with only two ANDs cannot take its required first step inside the plane.

## Prior work

The scalar quadratic cost and general theory of two forms are due to Mirwald and Schnorr. The Keccak reference and Mella, Mehrdad and Daemen give the χ output-mask rank distribution. De Meyer and Bilgin classify balanced quadratic maps up to affine equivalence. MF-165 reports equality of unrestricted and quadratic complexity for dimension-three quadratic spaces on at most five variables. The evidence here gives the explicit χ₅ joint-readout census and the dimension-four criterion. [Mirwald–Schnorr](https://doi.org/10.1016/0304-3975(92)90235-8) · [Keccak reference](https://keccak.team/files/Keccak-reference-3.0.pdf) · [Mella–Mehrdad–Daemen](https://doi.org/10.1007/s12095-023-00639-1) · [De Meyer–Bilgin](https://doi.org/10.13154/tosc.v2019.i2.169-192) · [MF-165](https://slopdealer.com/research/papers/mf-165/)
