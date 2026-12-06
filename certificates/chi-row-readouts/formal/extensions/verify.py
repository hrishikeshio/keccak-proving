"""Check the reductions to hard FIPS chi hyperplanes using all 32 Boolean inputs."""
import argparse
from collections import Counter
import json
from pathlib import Path


def xor_span(values):
    out = {0}
    for value in values:
        if value not in out:
            out |= {a ^ value for a in out}
    return out


def xor_basis(values):
    independent, current = [], {0}
    for v in sorted(values):
        if v not in current:
            independent.append(v)
            current |= {a ^ v for a in current}
    return independent


def parity(x):
    return x.bit_count() % 2


def chi(x):
    def bit(i):
        return x >> (i % 5) & 1
    return sum((bit(i) ^ ((1^bit(i+1)) & bit(i+2))) << i for i in range(5))


def table(f):
    return sum(f(x) << x for x in range(32))


LINEAR = [table(lambda x: parity(a & x)) for a in range(32)]
READ = [table(lambda x: parity(m & chi(x))) for m in range(32)]
AFFINE = [2**32-1, *(LINEAR[1 << j] for j in range(5))]


def span_key(space):
    return f'{sum(1 << m for m in space):08x}'


def enumerate_spaces():
    layer = {frozenset({0})}
    spaces = {}
    for dim in range(6):
        for u in layer:
            spaces[span_key(u)] = (u, dim)
        if dim < 5:
            layer = {u | frozenset(x ^ a for x in u) for u in layer for a in range(1,32) if a not in u}
    return spaces


def connected(n):
    return any(sum(1 << ((i+j)%5) for j in range(length)) == n for i in range(5) for length in range(1,6))


def apply_input(rows, x):
    return sum(parity(a & x) << i for i,a in enumerate(rows))


def products(pairs):
    assert all(len(p)==2 and all(isinstance(a,int) and 0<=a<32 for a in p) for p in pairs)
    return [LINEAR[a] & LINEAR[b] for a,b in pairs]


def verify(circuits, reductions):
    if not __debug__:
        raise RuntimeError("Run Python with assertion checking enabled")
    spaces = enumerate_spaces()
    assert len(spaces) == 374 and set(spaces) == set(circuits)
    counts = Counter()
    used = set()
    for key,(u,d) in spaces.items():
        row = circuits[key]
        cost = row['and_count']
        assert row['dimension'] == d and d <= cost <= d+1
        upper = row['gates']
        assert len(upper) == cost
        wires = xor_span(AFFINE + products(upper))
        assert all(READ[m] in wires for m in u), ('upper',key)
        if cost > d:
            used.add(key)
            cert = reductions[key]
            n, rows, extra = cert['hard_normal'], cert['input_rows'], cert['extra_products']
            assert 0<n<32 and not connected(n)
            assert len(rows)==5 and all(isinstance(a,int) and 0<=a<32 for a in rows)
            assert len({apply_input(rows,x) for x in range(32)})==32, ('singular',key)
            assert len(extra)==4-d, ('extra gate count',key)
            wires = xor_span(AFFINE + [READ[m] for m in xor_basis(u)] + products(extra))
            for mask in range(32):
                if parity(mask & n)==0:
                    t = table(lambda x: parity(mask & chi(apply_input(rows,x))))
                    assert t in wires, ('transformed output',key,mask)
        counts[d,cost] += 1
    assert set(reductions) == used
    return counts


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('circuits',type=Path)
    p.add_argument('reductions',type=Path)
    a = p.parse_args()
    counts = verify(json.loads(a.circuits.read_bytes()),json.loads(a.reductions.read_bytes()))
    print(f'All {sum(counts.values())} spaces verified; {sum(v for (d,c),v in counts.items() if d<c)} hard-space reductions.')
    for d in range(6):
        print(f'dimension {d}: ' + ', '.join(f'{v} at cost {c}' for (dim,c),v in sorted(counts.items()) if dim==d))
