"""The finite part of the proof, using only six vertices. Python 3.10+.
A bit records the sign of one coordinate on one unoriented edge.
"""
from collections import Counter
from itertools import combinations, permutations

E = list(combinations(range(6),2))
ALL = (1 << 15)-1


def edges(U):
    return sum(1 << j for j,(x,y) in enumerate(E) if x in U and y in U)


Q = {edges(U) for U in combinations(range(6),4)}
TRI = [edges(U) for U in combinations(range(6),3)]


def allowed(skipped):
    need = Q-set(skipped)
    return {m for m in range(ALL+1) if
            all(2 <= (m & q).bit_count() <= 4 for q in need)}


def triangles(cols):
    for T in TRI:
        parts = Counter(min(c & T, T ^ (c & T)) for c in cols)
        if max(parts.values()) > 2:
            return False
    return True


def no_flat():
    ok = allowed([])
    # Complement each nonreference column to make bit 0 vanish.
    vertices = {x for x in ok if not (x & 1)}
    later = {a:{b for b in vertices if b > a and (a^b) in ok} for a in vertices}
    total = Counter()
    for a in vertices:
        for b in later[a]:
            ab = later[a] & later[b]
            for c in ab:
                abc = ab & later[c]
                for d in abc:
                    labels = [sum(((x >> j) & 1) << i for i,x in enumerate((a,b,c,d)))
                              for j in range(15)]
                    if len(set(labels)) == 15:
                        total['distinct'] += 1
                    else:
                        assert len(set(labels)) == 5
                        assert all(len({k for e,k in zip(E,labels) if x in e}) == 5
                                   for x in range(6))
                        assert any(all((k^z).bit_count() in (1,4) for k in labels)
                                   for z in range(16))
                        total['matchings'] += 1
                    total['six axes'] += len(abc & later[d])
    print('No flat block:',len(vertices),'normalized masks',dict(total))
    assert total['distinct'] == 180 and total['matchings'] == 30
    return total['six axes']


def one_or_two():
    # Allow both exceptions, including the case in which only the first is flat.
    A,B = edges(range(4)), edges((0,1,4,5))
    ok = allowed([A,B])
    cuts = [sum(1 << j for j,(x,y) in enumerate(E)
                if y < 4 and ((x in side) != (y in side)))
            for side in ((0,1),(0,2),(0,3))]
    bucket = {u:[x for x in ok if (x & A)==u] for u in [0]+cuts}
    count = good = 0
    for u,v in permutations(cuts,2):
        for a in bucket[0]:
            bs = [x for x in bucket[u] if (x^a) in ok]
            ds = [x for x in bucket[v] if (x^a) in ok]
            for b in bs:
                for c in bs:
                    if (b^c) not in ok:
                        continue
                    for d in ds:
                        if (d^b) in ok and (d^c) in ok:
                            count += 1
                            good += triangles((0,a,b,c,d))
    print('One or two flat blocks:',count,'before triangles,',good,'after')
    assert count == 192 and good == 0


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    more = no_flat()
    one_or_two()
    assert more == 0
