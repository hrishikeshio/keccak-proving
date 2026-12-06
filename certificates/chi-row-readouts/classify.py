"""Exact unrestricted XOR-AND costs for the output projections of Keccak's five-bit chi row."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path


def extend(space, vector):
    return space.union(v ^ vector for v in space)


def span(generators):
    result = frozenset({0})
    for g in generators:
        if g not in result:
            result = extend(result, g)
    return result


def subspaces():
    by_dimension = [{frozenset({0})}]
    for _ in range(5):
        by_dimension.append({extend(space, v) for space in by_dimension[-1] for v in range(1, 32) if v not in space})
    return by_dimension


def linear_table(mask):
    return sum(((x & mask).bit_count() % 2) << x for x in range(32))


LINEAR = [linear_table(mask) for mask in range(32)]
EDGES = [LINEAR[1 << ((i + 1) % 5)] & LINEAR[1 << ((i + 2) % 5)] for i in range(5)]


def edge_table(mask):
    table = 0
    for i, edge in enumerate(EDGES):
        if mask >> i & 1:
            table ^= edge
    return table


TABLES = [edge_table(mask) for mask in range(32)]
MASK = {table: i for i, table in enumerate(TABLES)}


def linear_part(table):
    # The callers use zero-constant functions. On the five unit vectors, the
    # truth table agrees with its linear part.
    return sum(((table >> (1 << i)) & 1) << i for i in range(5))


def check_chi_coordinates():
    full = (1 << 32) - 1
    coord = [LINEAR[1 << i] for i in range(5)]
    chi = [coord[i] ^ ((full ^ coord[(i + 1) % 5]) & coord[(i + 2) % 5]) for i in range(5)]
    for mask in range(32):
        output = 0
        for i, y in enumerate(chi):
            if mask >> i & 1:
                output ^= y
        assert output ^ LINEAR[linear_part(output)] == TABLES[mask]


def next_masks(space):
    # Operands with constant 1 give the same directions modulo the available
    # span, since (a+1)(b+1) = ab+a+b+1. Repeated operands also add nothing.
    signals = [(TABLES[edge] ^ LINEAR[affine], affine) for edge in space for affine in range(32)]
    generators = set()
    for (a, ma), (b, mb) in combinations(signals, 2):
        # At each unit input the quadratic representatives vanish. Thus ma&mb
        # gives the linear part of ab, since ab is also zero at the origin.
        new = MASK.get((a & b) ^ LINEAR[ma & mb])
        if new is not None and new not in space:
            generators.add(new)
    return generators


def affine_products():
    products = {}
    for a, b in combinations(range(1, 32), 2):
        truth = (LINEAR[a] & LINEAR[b]) ^ LINEAR[a & b]
        products.setdefault(truth, (a, b))
    assert len(products) == 155
    return products


def independent_rows(rows):
    available = frozenset({0})
    basis = []
    for row in sorted(rows):
        if row not in available:
            basis.append(row)
            available = extend(available, row)
    return basis, available


def upper_witness(space, d, products):
    target = frozenset(TABLES[v] for v in space)
    for extra in (0, *products):
        enlarged = extend(target, extra)
        basis, available = independent_rows(enlarged.intersection(products))
        if target <= available:
            assert len(basis) <= d + 1
            gates = [products[g] for g in basis]
            # Replay every chosen gate as a 32-entry Boolean truth table.
            replay = [(LINEAR[a] & LINEAR[b]) ^ LINEAR[linear_part(LINEAR[a] & LINEAR[b])] for a, b in gates]
            assert target <= span(replay)
            return gates
    raise ValueError(f'No circuit for the target subspace {sorted(space)}')


def classify():
    check_chi_coordinates()
    spaces = subspaces()
    assert list(map(len, spaces)) == [1, 31, 155, 155, 31, 1]
    reachable = [{frozenset({0})}]
    for r in range(5):
        reachable.append({extend(h, m) for h in reachable[r] for m in next_masks(h)})
    products = affine_products()
    catalog = {}
    for d, layer in enumerate(spaces):
        counts = Counter()
        for space in sorted(layer, key=sorted):
            lower = d if space in reachable[d] else d + 1
            gates = upper_witness(space, d, products)
            assert len(gates) == lower
            key = f'{sum(1 << v for v in space):08x}'
            catalog[key] = {'dimension': d, 'and_count': lower, 'gates': gates}
            counts[lower] += 1
        print(f'dimension {d}: {dict(sorted(counts.items()))}')
    return catalog


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--catalog', type=Path, help='write every target and its linear-operand AND circuit')
    parser.add_argument('--compare', type=Path, help='compare every cost with the independent ANF receipt')
    args = parser.parse_args()
    catalog = classify()
    costs = {k: v['and_count'] for k, v in catalog.items()}
    canonical = json.dumps(costs, sort_keys=True, separators=(',', ':')).encode('ascii')
    print(f'{len(catalog)} exact costs, SHA-256 {sha256(canonical).hexdigest()}')
    if args.catalog:
        args.catalog.write_bytes((json.dumps(catalog, indent=2, sort_keys=True) + '\n').encode('ascii'))
    if args.compare:
        other = json.loads(args.compare.read_bytes())['witnesses']
        assert costs == {key: value['and_count'] for key, value in other.items()}
        print('All costs agree with the independent ANF implementation.')


if __name__ == '__main__':
    main()
