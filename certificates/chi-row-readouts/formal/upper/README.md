# Lean upper bounds for χ-row readouts

Each witness is a list of products of two linear forms in the five input
bits. One list serves all readouts in its subspace. Each output uses an XOR
of selected products and a free linear correction. Lean checks the identity
for every input. The correction accounts for both the linear part of χ and
the diagonal terms from Boolean multiplication.

- `ChiReadoutUpper.hyperplane` covers every nonzero normal mask. A cyclically
  connected normal uses at most four products. Other normals use at most five.
  `connectedNormalCount` certifies that 21 of the 31 normals are connected.
- `ChiReadoutUpper.catalogueUpper` checks the upper bounds for all 374 listed
  subspaces. `catalogueCount` certifies the length of the list. The
  [parent certificate](../../README.md) checks coverage of all subspaces and
  the unrestricted lower bounds.

Use Lean 4.36.0 at commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`
and a Mathlib checkout at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
with the compiled dependencies available to Lake. Run the replay with
Python 3 and the pinned Lean/Lake binaries on your path.

```sh
bash replay.sh /path/to/mathlib /path/to/fresh/output
```

The replay checks table regeneration against the certificate's parent
`verify.py` and `receipt.json`. It compiles the five Lean modules with
`--trust=0` and writes the axiom reports to the output directory. The
source hashes, compiler version, and axiom sets are recorded in
[compiler-receipt.json](compiler-receipt.json).
