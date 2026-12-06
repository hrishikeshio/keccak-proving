# Exact AND costs of all 31 FIPS χ hyperplanes

`ChiExact31.exact` determines the exact number of binary AND gates required
to compute every readout orthogonal to any nonzero five-bit FIPS 202 χ
normal. The answer is four when its support is a nonempty cyclic interval
and five otherwise. XOR and constants are free. Gate operands may use
any earlier AND outputs.

The general dimension bound gives four for every normal. The checked
common-gate constructions attain four for connected normals.
`ChiExact31.disconnectedOrbits` partitions the ten other normals into
the two rotation families supported on `{0,2}` and `{0,1,3}`. The native
`ChiBoolean.exact` proof and the independently checked second orbit each
supply an exact lower bound and an attaining program of size five.

The offline replay combines the unchanged native artifact with the
exact dependency snapshots in `sources/`, then checks the complete proof
with Lean at trust level zero. Use Lean 4.36.0 at commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and Python 3.

```sh
bash replay.sh /path/to/mathlib /path/to/fresh/output
```

The output directory contains the generated proof source, its Lean
object, and the compiler log. The replay uses no precompiled research
modules. Mathlib's pinned compiled libraries are required.

The clean replay checked the 79,103-byte assembled source. The receipt records its SHA-256 digest, the compiler version and the axioms used by the 14 reported declarations. [Compiler receipt](compiler-receipt.json)

Contribution by Hrishikesh Huilgolkar (@hrishikeshio), with AI assistance.
