# Four Keccak readouts require five AND gates

Hrishikesh Huilgolkar (@hrishikeshio)

Consider the output bits of a five-bit Keccak χ row. A circuit must return bit 1, bit 3, bit 4 and the XOR of bits 0 and 2. These four jointly requested values require exactly five binary AND gates, even when an AND can use any earlier gate. The five usual cycle-edge products attain that cost. All affine operations are free. [Lean proof](FourReadouts.lean) · [Computational classification of the 374 readout spaces](../classification.md)

The proof rules out four gates symbolically. The six-dimensional space of affine signals grows by at most one dimension per AND. Exposing the four specified outputs requires ten dimensions. At four gates the circuit must therefore remain inside their ten-dimensional span. Comparing selected coefficients of a product shows that every legal product from a particular nine-dimensional subspace stays in that subspace whenever the product belongs to the ten-dimensional span. Its missing direction is one of the requested readouts.

Use Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From that Mathlib checkout run the command below with the source's path. The final command in the file prints the theorem's axioms.

```sh
lake env lean --trust=0 /path/to/FourReadouts.lean
```
