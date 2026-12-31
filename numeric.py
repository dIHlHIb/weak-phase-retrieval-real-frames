"""Deterministic numerical search. Run from this directory with Python 3.
Only candidates within 1e-8 on every split proceed to conditioning.
"""
from itertools import combinations
from math import sqrt
from random import Random
from check import dot, failure, signs


def unit(v):
    s = sqrt(dot(v,v))
    return tuple(x/s for x in v)


def profile(rows):
    # Orthogonalize the rows. The residual diagonal of I-Q^T Q gives
    # the squared entries of the unit normal to their span.
    basis = []
    for u in rows:
        for v in basis:
            c = dot(u,v)
            u = tuple(a-c*b for a,b in zip(u,v))
        if dot(u,u) < 1e-28:
            return None
        basis.append(unit(u))
    return [1-dot(col,col) for col in zip(*basis)]


def objective(rows, splits):
    worst = val = 0.
    for I,J in splits:
        a = profile(rows[i] for i in I)
        b = profile(rows[i] for i in J)
        if a is None or b is None:
            return float('inf'),float('inf')
        for x,y in zip(a,b):
            diff = x-y
            val += diff*diff
            worst = max(worst,abs(diff))
    return val/len(splits),worst


def conditioned(rows):
    # Positive Cholesky pivots on F F^T - 10^-12 I for every square subarray.
    n = len(rows[0])
    for B in combinations(rows,n):
        L = [[0.]*n for _ in B]
        for i in range(n):
            for j in range(i+1):
                z = dot(B[i],B[j])-dot(L[i],L[j])
                if i != j:
                    L[i][j] = z/L[j][j]
                else:
                    if z <= 1.e-12:
                        return False
                    L[i][i] = sqrt(z-1.e-12)
    return True


def search(n):
    rng = Random(6143+n)
    m = 2*n-2
    splits = [(I,tuple(i for i in range(m) if i not in I))
              for I in combinations(range(m),n-1) if I[0]==0]
    if n < 4:
        control = list(map(unit,signs(n)))
        assert objective(control,splits)[1] <= 1e-8 and conditioned(control)
        print('control',n,'passed')
        return
    tested = short = good = 0
    best = (float('inf'),)
    def evaluate(R):
        nonlocal tested, short, good, best
        tested += 1
        val,err = objective(R,splits)
        if err <= 1.e-8:
            short += 1
            if conditioned(R):
                good += 1
                print('screen candidate',R)
        if err < best[0]:
            best = (err,val,R)
        return val
    # Each update constructs a new list so the incumbent remains unchanged.
    for run in range(4):
        if run < 2:
            init = rng.sample(signs(n),m)
            rows = [unit([v+rng.gauss(0,.12) for v in r]) for r in init]
        else:
            rows = [unit([rng.gauss(0,1) for _ in range(n)]) for _ in range(m)]
        loss = evaluate(rows)
        for k in range(400):
            i = rng.randrange(m)
            cand = rows.copy()
            cand[i] = unit([v+rng.gauss(0,.3*.015**(k/400)) for v in rows[i]])
            new = evaluate(cand)
            if new < loss:
                loss,rows = new,cand
    err,val,R = best
    print('dimension',n,'tested',tested,'within tolerance',short,'conditioned among those',good)
    print('best worst difference',format(err,'.10g'),'loss',format(val,'.10g'),
          'conditioned',conditioned(R))
    for scale in (1,5,100,10000):
        Z = [tuple(round(x*scale) for x in r) for r in R]
        assert failure(n,Z)
    print('four rounded candidates rejected exactly')
    assert good == 0


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    for dimension in range(2,6):
        search(dimension)
