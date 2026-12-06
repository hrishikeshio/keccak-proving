# Exact AND cost for the five rotations of χ normal 00101

`ChiRotation.exactFipsHyperplane` gives the exact minimum of five binary AND
gates to compute all FIPS 202 χ readouts perpendicular to a rotated normal
`00101`. The program model allows operands to use any previously saved AND
outputs and free XOR and constants. For bit zero at the right, the five
normal masks are `00101`, `01010`, `10100`, `01001`, and `10010`.

`Rotation.lean` proves that precomposing signals with an input permutation
preserves the set of achievable costs. It specializes this to the four basis
outputs for each normal and accounts for the coordinate shift in the native
base proof. `Orbit.lean` checks orthogonality and shows that the four basis
outputs express exactly the required family by free linear combinations.

The bundled `native-source.json` is the unchanged `ChiBoolean.exact` native
artifact. Its SHA-256 is
`a124fb683c3c8ba28327b8c953e077691646a3ffc43ac37b5f0b514b7e0b4c71`.
The offline assembler checks this digest before appending the two proof
sections. The resulting source includes the original theorem and
recompiles it alongside both extensions.

Use Lean 4.36.0 at commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`
and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with compiled Lake
dependencies. Run the replay with Python 3 and those Lean/Lake binaries on
your path.

```sh
bash replay.sh /path/to/mathlib /path/to/fresh/output
```

The replay leaves the combined `Rotations.lean` and its trust-zero compiler
log in the output directory. See [compiler-receipt.json](compiler-receipt.json)
for the source digests and checked axiom sets.
