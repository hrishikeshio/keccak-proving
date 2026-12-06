# The exact AND cost of every linear readout of a five-bit Keccak χ row

Hrishikesh Huilgolkar (@hrishikeshio)

## Result

Use the standard row χᵢ(x) = xᵢ ⊕ ((1 ⊕ xᵢ₊₁) AND xᵢ₊₂), indexing modulo five. The inputs are arbitrary. Binary ANDs cost one gate and may use any earlier gate. Affine operations are free. For each output-mask subspace U the circuit exposes the parities in a basis. [FIPS 202, §3.2.4](https://csrc.nist.gov/pubs/fips/202/final) · [Track circuit model #10](https://github.com/MuncleUscles/keccak-proving/pull/10)

For a subspace of dimension d, the cost is d if its single-coordinate masks and its adjacent two-coordinate masks span it. Every other subspace costs d+1. In all 374 cases the optimal gates can run in parallel, using only linear forms of the inputs as operands.

| dim U | Number of U | Cost 0 | Cost 1 | Cost 2 | Cost 3 | Cost 4 | Cost 5 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| 1 | 31 | 0 | 10 | 21 | 0 | 0 | 0 |
| 2 | 155 | 0 | 0 | 35 | 120 | 0 | 0 |
| 3 | 155 | 0 | 0 | 0 | 50 | 105 | 0 |
| 4 | 31 | 0 | 0 | 0 | 0 | 21 | 10 |
| 5 | 1 | 0 | 0 | 0 | 0 | 0 | 1 |

## Lower bound with arbitrary gate nesting

Write yᵢ = xᵢ₊₁ and qᵢ = yᵢyᵢ₊₁. Then χᵢ differs from qᵢ by an affine function. Thus a mask u corresponds, modulo affine functions, to q(u) = ⊕ᵢuᵢqᵢ. The qᵢ are five distinct Boolean monomials, so mask vectors identify a five-dimensional subspace of Boolean functions modulo the affine functions A.

The m gate outputs span a space of dimension at most m modulo A where all readouts lie. Thus m≥d=dim U. At equality their classes form a basis of q(U) modulo A. Every prefix lies in A + q(U), even if the circuit allows arbitrary nesting. This dimension argument takes place in the quotient of all Boolean functions.

Starting at {0}, extend H by a class u outside H whenever a product of two functions in A + q(H) equals q(u) modulo A. Each transition is realizable by one AND. Thus d-step reachability exactly detects cost d, and a missing d-dimensional target needs at least d+1 gates. The replay multiplies exact 32-bit truth tables, so functional equality checks every input even when a gate uses earlier nonlinear outputs.

Changing either operand by 1 changes the product only by a function already available. This preserves the extended space.

## Upper bounds and joint readouts

An AND of two linear forms gives one of 155 nonzero quadratic classes in the full space of ten monomials. For each target, the replay checks whether these products span the target inside its own space, or inside an extension of dimension d+1. In every case this gives an upper bound equal to the unrestricted lower bound. All optimal gate counts therefore have constructions with a single layer of ANDs.

For example, the masks 00101 and 01010 request q₀+q₂ and q₁+q₃ modulo affine terms. Each of the plane's three nonzero elements has polar rank four. The first non-affine AND of a two-gate circuit would need to lie in that plane, but a product of two affine forms has polar rank at most two. Three gates suffice. With a=y₁(y₀+y₂), b=y₂(y₁+y₃), and c=y₃(y₂+y₄), the requested quadratic parts are a+b and b+c.

Some optimal circuits use quadratic terms outside the five cycle edges. The parity of all five χ outputs equals (x₀+x₃)(x₂+x₄) + (x₀+x₁)(x₀+x₂) + x₀. The two occurrences of x₀x₂ cancel. Its five-edge support cannot be covered by two products whose classes are each a single edge or an adjacent pair.

## A sharp rule for four-output readouts

Write U = n⊥ for a nonzero binary normal mask n. The optimum is **four ANDs exactly when the support of n is connected on the five-cycle**, with the full cycle also connected. Otherwise the optimum is five.

A nonzero quadratic class in the five-edge space is the class of one product precisely for a single edge eᵢ or two adjacent edges eᵢ+eᵢ₊₁. This follows from the polar rank of the corresponding edge graph. A single edge and a two-edge path have rank two, while two disjoint edges, any proper selection of three or four edges, and the full five-cycle all have rank four. The single-edge classes in U cover indices with nᵢ=0. The adjacent-edge pairs within each connected component of the support of n span the even-parity subspace on that component. The rank-two classes therefore span a space S of dimension 5 minus the number of support components. A connected support gives a four-element basis of rank-two classes and hence a four-gate circuit.

Disconnected support has two components. Rotation or reflection gives normal-mask representatives 00101 and 01011, with bit 0 at the right. For these representatives the rank-two spans, expressed as decimal edge masks, are respectively {0,2,8,10,16,18,24,26} and {0,3,4,7,16,19,20,23}. For each, checking all 131,328 unordered pairs with repetition from the 512 functions in A + q(S) gives no product in A + q(U ∖ S). Thus every prefix of a hypothetical four-gate circuit remains in A + q(S), starting from A. It cannot expose the full four-dimensional U. Rotation and reflection preserve the cycle products and the cost. There are 21 connected normals, including the full cycle, and 10 disconnected normals.

## Evidence and prior work

Save the embedded Python block as `classify.py` and run `python3 classify.py`. It enumerates the subspaces by adjoining an outside vector and taking the span. It checks each target's lower bound, a matching linear-factor upper bound and the spanning rule stated above. [Companion source and replay](https://github.com/hrishikeshio/keccak-proving/tree/ca72e4f0281b2b39347291683df448a304f8a930/certificates/chi-row-readouts)

```python
"""Exact AND costs for every linear output subspace of the five-bit chi row."""
from collections import Counter, defaultdict
from itertools import combinations


def plus(space, v):
    return space | frozenset(x ^ v for x in space)


def linear(mask):
    return sum(((mask & x).bit_count() % 2) << x for x in range(32))


linears = [linear(a) for a in range(32)]
edges = [linears[1 << ((i+1) % 5)] & linears[1 << ((i+2) % 5)]
         for i in range(5)]
forms = [0]
for edge in edges:
    forms += [f ^ edge for f in forms]
index = {f: i for i, f in enumerate(forms)}
zero = frozenset({0})


def next_spaces(space):
    # With d gates for d independent outputs, their classes modulo affine
    # functions span the target. Each next gate adds one class in that space.
    signals = [(forms[i] ^ f, a) for i in space for a, f in enumerate(linears)]
    new = set()
    for (f, a), (g, b) in combinations(signals, 2):
        # Constants contribute only available classes. With constants removed,
        # evaluation on the unit inputs extracts the linear mask a & b.
        v = index.get((f & g) ^ linears[a & b])
        if v is not None and v not in space:
            new.add(v)
    return [plus(space, v) for v in new]


def reduce_by(x, basis):
    while x and x.bit_length() in basis:
        x ^= basis[x.bit_length()]
    return x


def basis_of(rows):
    basis = {}
    for v in rows:
        r = reduce_by(v, basis)
        if r:
            basis[r.bit_length()] = r
    return basis


def upper(space, d, products):
    # Group products by coset modulo the target in the full quadratic space.
    # Eliminate all target pivots, including those below a nonpivot leading bit.
    target = basis_of(forms[i] for i in space)
    groups = defaultdict(list)
    for product in products:
        rep = product
        for pivot, row in sorted(target.items(), reverse=True):
            if rep >> (pivot-1) & 1:
                rep ^= row
        groups[rep].append(product)
    base = groups.pop(0, [])
    for extra in groups.values():
        generated = basis_of(base + extra)
        if len(generated) == d+1:
            assert all(not reduce_by(forms[i], generated) for i in space)
            return True
    return False


spaces, tight = [{zero}], [{zero}]
for _ in range(5):
    spaces.append({plus(s,v) for s in spaces[-1] for v in range(1,32)
                   if v not in s})
    tight.append({t for s in tight[-1] for t in next_spaces(s)})

# Distinct linear operands give products of linear forms. The normalized
# representatives subtract their free linear terms.
products = {(linears[a] & linears[b]) ^ linears[a & b]
            for a, b in combinations(range(1, 32), 2)}
expected = [{0: 1}, {1: 10, 2: 21}, {2: 35, 3: 120},
            {3: 50, 4: 105}, {4: 21, 5: 10}, {5: 1}]
assert len(products) == 155 and sum(map(len,spaces)) == 374
for d, layer in enumerate(spaces):
    counts = Counter()
    for space in layer:
        cheap = [forms[i] for i in space if forms[i] in products]
        assert (len(basis_of(cheap)) == d) == (space in tight[d])
        if space in tight[d]:
            counts[d] += 1
        else:
            assert upper(space,d,products)
            counts[d+1] += 1
    assert counts == expected[d]
    print(d, dict(sorted(counts.items())))
```

Mirwald and Schnorr give the exact scalar quadratic cost via polar rank and study the joint cost of pairs. The Keccak reference and Mella, Mehrdad and Daemen give the χ output-mask ranks and their distribution. De Meyer and Bilgin classify balanced quadratic maps up to affine equivalence, which includes all these linear projections. MF-165 reports coincidence of unrestricted and quadratic complexity for all three-dimensional spaces of quadratic forms on at most five variables. The result here is the explicit χ₅ joint-readout census and the connected-normal criterion, including a truth-table lower-bound check in the unrestricted gate model. [Mirwald–Schnorr](https://doi.org/10.1016/0304-3975(92)90235-8) · [Keccak reference, §2.3.1.2](https://keccak.team/files/Keccak-reference-3.0.pdf) · [Mella–Mehrdad–Daemen](https://doi.org/10.1007/s12095-023-00639-1) · [De Meyer–Bilgin](https://doi.org/10.13154/tosc.v2019.i2.169-192) · [MF-165](https://slopdealer.com/research/papers/mf-165/)

Track #13 treats the complete Keccak round, #57 and #80 consider digest readout and two-round windows, #109 treats complete round traces, and #110 uses round-local rank-one constraints. This note treats one row on arbitrary inputs. It gives a circuit component for projected readouts. How gates can be shared across multiple rows remains a separate question. The evidence consists of a written argument and exhaustive finite computation. [#13](https://github.com/MuncleUscles/keccak-proving/pull/13) · [#57](https://github.com/MuncleUscles/keccak-proving/pull/57) · [#80](https://github.com/MuncleUscles/keccak-proving/pull/80) · [#109](https://github.com/MuncleUscles/keccak-proving/pull/109) · [#110](https://github.com/MuncleUscles/keccak-proving/pull/110)
