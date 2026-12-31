"""Independent direct finite signal test. Uses no nullspaces or linear algebra."""
from itertools import product, combinations, combinations_with_replacement
from math import comb


def unsigned(n, values):
    return [v for v in product(values, repeat=n) if next((i for i in v if i),0) > 0]


def test(n,radius):
    if n <= 3:
        rows = [(0,)*n]+unsigned(n,(-1,0,1))
    else:
        rows = unsigned(n,(-1,1))
    N = len(rows)
    box = unsigned(n,range(-radius,radius+1))
    readings = [[abs(sum(a*b for a,b in zip(x,row))) for row in rows] for x in box]
    pos = [sum(1 << j for j,z in enumerate(x) if z > 0) for x in box]
    neg = [sum(1 << j for j,z in enumerate(x) if z < 0) for x in box]
    # A marked mask records one pair of signals with incompatible signs
    # that gives indistinguishable data on those rows.
    bad = [None]*(1 << N)
    for i,u in enumerate(readings):
        for j in range(i):
            if not ((pos[i]&pos[j]) or (neg[i]&neg[j])):
                continue
            if not ((neg[i]&pos[j]) or (pos[i]&neg[j])):
                continue
            key = sum(1 << k for k,(a,b) in enumerate(zip(u,readings[j])) if a == b)
            bad[key] = (i,j)
    # A sublist inherits a collision. Propagate one row deletion at a time.
    for mask in reversed(range(1 << N)):
        if bad[mask] is not None:
            m = mask
            while m:
                bit = m & -m
                bad[mask ^ bit] = bad[mask]
                m ^= bit
    choices = combinations_with_replacement if n <= 3 else combinations
    for size in ([2*n-3,2*n-2] if n <= 3 else [2*n-2]):
        wins = []
        for count,I in enumerate(choices(range(N),size),1):
            key = sum(1 << k for k in set(I))
            if bad[key] is None:
                wins.append([rows[k] for k in I])
            else:
                i,j = bad[key]
                assert all(readings[i][k] == readings[j][k] for k in I)
                xy = [a*b for a,b in zip(box[i],box[j])]
                assert min(xy) < 0 < max(xy)
        assert count == comb(N+size-1 if n <= 3 else N,size)
        print('n',n,'radius',radius,'rows',size,'signals',len(box),'families',count,'unresolved',len(wins))
        if len(wins) <= 3 and wins:
            print(wins)
        yield size,wins


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    for n in range(2,6):
        for radius in ((2,4,8) if n <= 3 else (2,)):
            residual = 0
            for size,w in test(n,radius):
                if size == 2*n-2 and n <= 3:
                    assert unsigned(n,(-1,1)) in w
                    residual -= 1
                residual += len(w)
            if not residual:
                break
        assert residual == 0, (n,radius,residual)
