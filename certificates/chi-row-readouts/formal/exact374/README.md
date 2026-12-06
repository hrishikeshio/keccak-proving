# Exact gate counts for 374 Keccak χ readout spaces

Given five input bits, a χ row produces five output bits. This result determines the smallest number of binary AND gates needed to return a requested family of output parities together. Constants and XOR gates are free. An AND gate may use any earlier gate output.

Let d be the dimension of the requested mask space. Mark all singleton masks and cyclically adjacent pairs contained in that space. If their XOR combinations generate the requested space, its minimum is d. Otherwise its minimum is d+1. Every listed optimum has a matching circuit.

| Dimension | Number attaining d | Number requiring d+1 |
| ---: | ---: | ---: |
| 0 | 1 | 0 |
| 1 | 10 | 21 |
| 2 | 35 | 120 |
| 3 | 50 | 105 |
| 4 | 21 | 10 |
| 5 | 1 | 0 |

`ChiAllReadouts.exactListed` states this rule for each of the 374 distinct subspaces in the catalogue. The examined inputs range over all 32 bit patterns. `ChiAllResults.catalogueExact` proves each minimum, and `ChiAllResults.uniqueRows` distinguishes the row keys. The existing upper-bound circuits are translated to the same unrestricted AND/XOR program used for the lower bounds.

For 118 rows the dimension bound is already sharp. For the other 256 rows, an assumed circuit computing their readouts is extended to compute a known five-AND problem. Each certificate describes an invertible change of input wires, additional products and the explicit XOR selection for each of the 16 reference outputs. Lean checks both inverse identities, all 4,096 requested output identities across the certificates and the association between each certificate and its actual catalogue row. [Four-dimensional reference theorem](../exact31/README.md) · [Independent Python replay](../extensions/README.md)

## Every output subspace

`ChiAllReadouts.exact` quantifies over an arbitrary subspace of the five output masks. Its conclusion gives the least attainable gate count directly from that subspace’s membership bits. The closure proof starts with the zero space and checks that adjoining any one of the 32 masks always leads to another catalogue entry. Induction over the members of an arbitrary subspace supplies its entry. The singleton and neighboring-pair rule therefore applies to every requested family of linear outputs. [Universal theorem](src/AllReadouts.lean) · [Subspace coverage](src/Coverage.lean)

To replay the universal result as well as every individual minimum, use a fresh output directory and run the complete driver.

```sh
bash replay.sh /path/to/mathlib /path/to/fresh/output
```

## Reproduce the listed minima

Use Python 3.10 or newer, GNU Bash, Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The pinned Mathlib checkout needs its compiled libraries. From this directory, run the command below with an empty output directory.

```sh
bash replay-listed.sh /path/to/mathlib /path/to/fresh/output
```

The replay rebuilds the shared hyperplane proof first, generates 32 Lean modules from the packed certificate data, and checks every module at trust level zero. The default uses two parallel processes for independent certificate batches. Set `CHI_REPLAY_JOBS=1` for a sequential run. Source files, compiler logs and Lean objects are left in the output directory. [Compiler receipt](compiler-receipt.json)

Contribution by Hrishikesh Huilgolkar (@hrishikeshio), with AI assistance.
