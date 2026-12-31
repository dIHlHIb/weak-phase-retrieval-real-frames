"""Exact searches and direct witnesses. Python 3.10+, standard library.
Rows are vectors. The integer nullspace algorithm uses row elimination,
not minors. Works for dependent and empty sublists as well.
"""
from itertools import combinations, combinations_with_replacement, product
from math import gcd
from random import Random


def dot(a, b):
    return sum(x*y for x, y in zip(a,b))


def data(rows, x):
    return tuple(abs(dot(a,x)) for a in rows)


def agree(x, y):
    z = [a*b for a,b in zip(x,y)]
    return min(z) >= 0 or max(z) <= 0


def primitive(x):
    g = gcd(*x) or 1
    return tuple(a//g for a in x)


def null(n, rows):
    """Track a basis of the common kernel, cutting it by one row at a time."""
    b = [tuple(int(i == j) for i in range(n)) for j in range(n)]
    for r in rows:
        v = [dot(r,x) for x in b]
        p = next((i for i,z in enumerate(v) if z),None)
        if p is None:
            continue
        b = [primitive(tuple(v[p]*s-z*t for s,t in zip(x,b[p])))
             for x,z in zip(b,v) if x != b[p]]
    return b


def clash(rows, u, v):
    """Use L1-normalized normals and return explicit equal-data signals."""
    a, b = sum(map(abs,u)), sum(map(abs,v))
    x = tuple(b*s+a*t for s,t in zip(u,v))
    y = tuple(b*s-a*t for s,t in zip(u,v))
    if agree(x,y):
        return None
    assert data(rows,x) == data(rows,y)
    return x,y


def split(n, rows, I):
    left = null(n, [rows[j] for j in I])
    right = null(n, [r for j,r in enumerate(rows) if j not in I])
    if not left or not right:
        return None
    for a,b in [(left,right),(right,left)]:
        for x in a:
            w = clash(rows, x,b[0])
            if w:
                return w
        if len(a) >= 2:
            # A nonzero combination killed on a coordinate where b[0] is nonzero.
            k = next(i for i,x in enumerate(b[0]) if x)
            u = tuple(a[1][k]*s-a[0][k]*t for s,t in zip(a[0],a[1]))
            w = clash(rows,u,b[0])
            assert w
            return w
    return None


def failure(n, rows):
    # All bipartitions, middle first. No full-spark assumption.
    m = len(rows)
    for k in range(m//2,-1,-1):
        for I in combinations(range(m), k):
            if m and k+k == m and I[0]:
                continue
            w = split(n,rows,I)
            if w:
                return w
    return None


def canonical(n):
    yield (0,)*n
    for i in range(n):
        for tail in product((-1,0,1), repeat=n-i-1):
            yield (0,)*i+(1,)+tail


def signs(n):
    return [(1,)+s for s in product((1,-1),repeat=n-1)]


def grid(n, m):
    wins = []
    for count, rows in enumerate(combinations_with_replacement(canonical(n),m),1):
        if failure(n,rows) is None:
            wins.append(rows)
    print('ternary projective multiset',n,m,'tested',count,'pass',len(wins))
    if wins:
        print('  winners',wins)
    return wins


def signed(n):
    wins = []
    for count, rows in enumerate(combinations(signs(n),2*n-2),1):
        if failure(n,rows) is None:
            wins.append(rows)
    print('sign lines',n,'tested',count,'pass',len(wins))
    return wins


def finite_data(n, rows, r):
    table = {}
    for x in product(range(-r,r+1),repeat=n):
        D = data(rows,x)
        for y in table.get(D,[]):
            if not agree(x,y):
                return x,y
        table.setdefault(D,[]).append(x)
    return None


def witness():
    rows = [(1,1,1,-1), (-1,1,1,1), (1,-1,1,1),
            (1,1,-1,-1), (1,-1,1,-1), (1,-1,-1,1)]
    x, y = (2,2,0,1), (1,1,0,-1)
    assert data(rows,x) == data(rows,y) == (3,1,1,3,1,1) and not agree(x,y)
    print('printed rows',data(rows,x),'products',tuple(a*b for a,b in zip(x,y)))
    w = finite_data(4,rows,2)
    assert w
    print('direct enumeration',w,data(rows,w[0]))
    assert failure(4,rows)
    # The 6 rows span, but some 4 rows are dependent.
    assert not null(4,rows)
    print('dependent four-sets (1-based)',[tuple(j+1 for j in I)
          for I in combinations(range(6),4) if null(4,[rows[j] for j in I])])


def main():
    if not __debug__:
        raise RuntimeError('Run without -O')
    witness()
    assert failure(1,[]) is None
    for n in (2,3):
        m = 2*n-2
        assert grid(n,m-1) == []
        assert grid(n,m) == [tuple(sorted(signs(n), key=list(canonical(n)).index))]
        assert finite_data(n, signs(n), 5) is None
        assert failure(n, signs(n)[:-1]+[(0,)*n])
        assert failure(n, signs(n)[:-1]+signs(n)[:1])
    # The non-sign, one-parameter four-row family from BOUNDARY.md.
    for p in (1,2,3,7):
        for q in (1,2,5):
            base = [(1,1,1),(1,-1,-1),(p,q,-q),(p,-q,q)]
            assert failure(3,base) is None
            broken = base[:3]+[(p+1,-q,q)]
            assert failure(3,broken)
    # Having five independent quadrics through the rows
    # in dimension five need not cause failure. Nine Vandermonde rows below suffice.
    rng = Random(314159)
    for n in (2,3,4,5):
        assert len(signed(n)) == (1 if n < 4 else 0)
        rows = [tuple(t**j for j in range(n)) for t in range(2*n-1)]
        assert failure(n,rows) is None
        if n >= 4:
            full = 0
            for _ in range(128):
                R = [tuple(rng.randint(-9,9) for _ in range(n)) for _ in range(2*n-2)]
                assert failure(n,R)
                full += all(not null(n,I) for I in combinations(R,n))
            print('integer arrays',n,'tested 128 full spark',full,'pass 0')
    print('All direct, nullspace and control checks passed.')


if __name__ == '__main__':
    main()
