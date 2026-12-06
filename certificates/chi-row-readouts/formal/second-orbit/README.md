# Second disconnected normal of the five-bit χ row

This standalone Lean certificate proves a closed-product obstruction for output-mask normal `01011`, complementing the separate formal result for normal `00101`. The conclusion quantifies over all products of trapped truth tables, so it applies even when an operand was computed using nonlinear intermediate signals.

Let yᵢ=xᵢ₊₁, with indices modulo five, and write qᵢ=yᵢyᵢ₊₁. The 512 trapped functions are the affine functions plus the span of q₀+q₁, q₂ and q₄. The other 512 functions in the target are the coset obtained by adding q₀+q₃. The nonzero normal `01011` selects positions 0, 1 and 3, so both forms q₀+q₁ and q₀+q₃ lie in its perpendicular output-mask subspace. Bit i of a truth table is evaluation at input y whose coordinate j is bit j of i. [FIPS 202, §3.2.4](https://csrc.nist.gov/pubs/fips/202/final)

`ChiClosure11.no_product_outside` proves that no two trapped functions have a product in the outside coset. If a product equals h, each operand must equal one everywhere h equals one. `mask_bound` checks that the set of trapped functions satisfying this implication contains only the constant one and at most one further function for every outside h. The product of any two functions from such a set is again one of them. `column_bit` proves the meaning of the packed factor-incidence columns, and `trapped_coordinates` and `outside_coordinates` identify the encoded forms. The finite checks use Lean's kernel reduction.

This package certifies the second-orbit product step. The separate circuit dimension and prefix argument is needed to turn it into a four-gate exclusion. The entire 374-subspace census remains available in the parent computational certificate. This package records a pinned local trust-zero replay. It carries no hosted six-checker receipt.

## Replay

Use Lean 4.36.0 at commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and a Mathlib checkout at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The replay expects Mathlib dependencies and compiled imports available. To fetch the required Mathlib cache from that checkout, run `lake exe cache get Mathlib.Data.Nat.Log Mathlib.Data.Fintype.Card Mathlib.Tactic.FinCases`. Then run from this directory:

```sh
bash replay.sh /path/to/pinned-mathlib
```

The runner checks the pins, compiles `Numeric.lean` first and checks `Logic.lean` in a separate Lean process, both with `--trust=0`. It keeps generated artifacts in a temporary directory and uses one Lean worker. Expect only `propext`, `Classical.choice` and `Quot.sound` across the reported declarations.

| Source | SHA-256 |
| --- | --- |
| `Numeric.lean` | `4b4c78e22305b1753a24190eace0952c82c665e954b10622e09845f18def1606` |
| `Logic.lean` | `b4e0a0f97b080e94c5d86a22ce910871e0c511336b938e2abb3f0fa6b479ab67` |

Contribution by Hrishikesh Huilgolkar (@hrishikeshio), with AI assistance. See the parent certificate for the prior work on quadratic forms and χ mask classes.
