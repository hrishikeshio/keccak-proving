# Four Keccak readouts require five AND gates

Hrishikesh Huilgolkar (@hrishikeshio)

Consider the output bits of a five-bit Keccak χ row. A circuit must return bit 1, bit 3, bit 4 and the XOR of bits 0 and 2. These four jointly requested values require exactly five binary AND gates, even when an AND can use any earlier gate. The five usual cycle-edge products attain that cost. All affine operations are free. [Lean proof](FourReadouts.lean) · [Computational classification of the 374 readout spaces](../classification.md)

The proof rules out four gates symbolically. The six-dimensional space of affine signals grows by at most one dimension per AND. Exposing the four specified outputs requires ten dimensions. At four gates the circuit must therefore remain inside their ten-dimensional span. Comparing selected coefficients of a product shows that every legal product from a particular nine-dimensional subspace stays in that subspace whenever the product belongs to the ten-dimensional span. Its missing direction is one of the requested readouts.

The native PR states the same minimum using explicit lists of gates. A free wire is a constant, an input bit, a saved gate result, or the XOR of two available wires. The paid operation appends the product of two available wires. The public verifier's local dependency audit traced 17,262 declarations to the three standard axioms. Its rendered statement is 16,682 bytes. All six hosted checkers accepted the submitted revision in 144 seconds. [Hosted verification](https://github.com/MuncleUscles/keccak-proving/runs/145901350070) [Native artifact](https://github.com/MuncleUscles/keccak-proving/blob/81968211ddea1fa1ede98932e1806c3883272da4/research/artifacts/chi-five-bit-joint-readouts.json) · [Audit receipt](native-render.json)

Rotating these four outputs preserves the optimum. The formal theorem quantifies over every linear combination of the outputs whose mask is orthogonal to the corresponding rotated normal. This establishes exact cost five for all five rotations of 00101. [Rotation theorem, replay and receipt](rotations/README.md)

The other five disconnected normals also require exactly five AND gates. Their shared proof transports a packed truth-table obstruction into the same circuit model and rotates the entire family of requested outputs. [Second disconnected orbit and full replay](second-orbit/README.md)

A single theorem now gives the exact minimum for every one of the 31 four-dimensional spaces. The 21 connected normal masks require four AND gates. The ten disconnected normal masks require five. [Complete theorem, source replay and compiler receipt](exact31/README.md)

The exact classification extends to all 374 subspaces of the five output masks. Lean verifies that the catalogue covers every subspace, proves the least achievable gate count and connects it to the singleton and adjacent-pair spanning test. [Universal theorem and reproducible proof](exact374/README.md)

Use Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From that Mathlib checkout run the command below with the source's path. The final command in the file prints the theorem's axioms.

```sh
lake env lean --trust=0 /path/to/FourReadouts.lean
```
