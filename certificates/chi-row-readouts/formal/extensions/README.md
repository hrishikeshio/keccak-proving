# Reducing all 374 χ readout costs to the four-output theorem

The minimum gate count for a smaller group of χ outputs can be certified by showing how cheaply those outputs complete a known five-gate problem. The source problem is the family of output parities in a subspace U of dimension d. The reference problem is one of the ten disconnected four-dimensional readout spaces. Each reference requires five ANDs, even with nested gates. [Exact Lean theorem](../exact31/README.md)

The certificate supplies an invertible linear change of the five inputs and at most 4−d additional products of linear input wires. Free XORs of the outputs in U, the added products, input bits and constants then compute every reference output on the changed inputs. An inverse change of the input wires gives a circuit for the original reference outputs at the same cost. Consequently a circuit with g ANDs for U would imply a circuit with g+4−d ANDs for a five-AND problem. This proves g ≥ d+1.

There are 256 spaces whose exact cost exceeds their dimension. For 246, the identity input map suffices. The other ten are three-dimensional and use a change of inputs and one extra AND. The file records five binary row masks for each input map and the two binary operand masks for each additional AND. The verifier tests invertibility and the output identities on all 32 Boolean inputs, including the affine terms in FIPS 202 χ. [Reduction data](reductions.json)

For every space, the dimension itself gives a lower bound. Project a wire onto its five adjacent quadratic coefficients by evaluating it at zero, each of two adjacent unit vectors and their sum, and XORing the four values. Affine wires project to zero. The five χ output coordinates project to five independent unit vectors, up to the cyclic indexing of their edges. A circuit's reachable output coefficients therefore lie in the span of the projections of its paid gates. A span of g vectors has dimension at most g.

The verifier generates every subspace of the five-dimensional mask space. For each one it also replays the upper-bound circuit on all inputs. This computation and the pinned Lean proof of the 31 reference minima together give matching bounds for all 374 cases. [Upper-bound circuits](../../circuits.json)

## Replay

From this directory, run the checker with Python 3.10 or newer. The optional second command regenerates the reduction data using elementary changes of input coordinates.

```sh
python3 -B verify.py ../../circuits.json reductions.json
python3 -B generate.py ../../circuits.json /tmp/chi-reductions.json
cmp reductions.json /tmp/chi-reductions.json
```

The committed reduction data has SHA-256 `814995df9c04959a71c86e78800ef731e4d5adae7948f49ce9375503c270751e`.

Contribution by Hrishikesh Huilgolkar (@hrishikeshio), with AI assistance.
