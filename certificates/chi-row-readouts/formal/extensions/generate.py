"""Find small truth-table certificates reducing a target to a five-AND hyperplane."""
import argparse
from collections import deque
from itertools import combinations
import json
from pathlib import Path
from verify import apply_input, connected, enumerate_spaces, parity, verify


PAIRS = list(combinations(range(5),2))
UNIT = tuple(1<<i for i in range(5))
EASY = {1<<i:(1<<((i+1)%5),1<<((i+2)%5)) for i in range(5)}
for i in range(5):
    EASY[(1<<i)|(1<<((i+1)%5))] = (1<<((i+2)%5), (1<<((i+1)%5))|(1<<((i+3)%5)))


def edge(i,j):
    return 1 << PAIRS.index(tuple(sorted((i,j))))


def quadratic(m):
    return sum(edge((i+1)%5,(i+2)%5) for i in range(5) if m>>i&1)


def substitute(q,i,j):
    result = q
    for k,(a,b) in enumerate(PAIRS):
        if q>>k&1 and i in (a,b) and j not in (a,b):
            result ^= edge(j, b if a==i else a)
    return result


def relabel(rows,i,j):
    return tuple(a ^ (1<<j) if a>>i&1 else a for a in rows)


def linear_mask(mask,rows):
    return sum(parity(mask & apply_input(rows,1<<i)) << i for i in range(5))


def solve(u,d,h,options,normal,rows):
    if not u<=h:
        return None
    span = set(u)
    gates = []
    for q,mask in options:
        if q not in span:
            span |= {v^q for v in span}
            gates.append([linear_mask(a,rows) for a in EASY[mask]])
    if span==h:
        assert len(gates)==4-d
        return {'hard_normal':normal,'input_rows':list(rows),'extra_products':gates}
    return None


def generate(circuits):
    wanted = {k:(frozenset(map(quadratic,u)),d) for k,(u,d) in enumerate_spaces().items()
              if circuits[k]['and_count']>d}
    queue = deque()
    for n in range(1,32):
        if not connected(n):
            masks = [m for m in range(32) if not parity(m&n)]
            h = frozenset(map(quadratic,masks))
            opts = tuple((quadratic(m),m) for m in sorted(EASY) if m in masks)
            queue.append((h,opts,n,UNIT,0))
    ops = {(i,j):[substitute(q,i,j) for q in range(1024)] for i in range(5) for j in range(5) if i!=j}
    seen = {h for h,*_ in queue}
    result = {}
    while wanted and queue:
        h,opts,n,rows,depth = queue.popleft()
        for k,(u,d) in list(wanted.items()):
            cert = solve(u,d,h,opts,n,rows)
            if cert is not None:
                result[k] = cert
                del wanted[k]
        if depth<3 and wanted:
            for (i,j),mapping in ops.items():
                newh = frozenset(mapping[v] for v in h)
                if newh not in seen:
                    seen.add(newh)
                    queue.append((newh,tuple((mapping[q],m) for q,m in opts),
                                  n,relabel(rows,i,j),depth+1))
    if wanted:
        raise ValueError(f'Uncovered output spaces: {sorted(wanted)}')
    verify(circuits,result)
    return result


if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('circuits',type=Path)
    p.add_argument('output',type=Path)
    a = p.parse_args()
    result = generate(json.loads(a.circuits.read_bytes()))
    a.output.write_bytes((json.dumps(result,separators=(',',':'),sort_keys=True)+'\n').encode())
    print(f'Wrote and verified {len(result)} reductions.')
