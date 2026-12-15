"""A local rank-four transition in arbitrary-rank serial exchange."""
from collections import defaultdict
from functools import cache

from rank_six import basis_graphs


def bits(m):
    while m:
        yield m & -m
        m &= m - 1


F, V, R, X, Y = 7, 56, 63, 64, 128
cells = [i | j for i in bits(F) for j in bits(V)]


def bases(graph):
    first, last = graph
    return (frozenset((F, V)) |
            frozenset(F ^ c for i, c in enumerate(cells) if first >> i & 1) |
            frozenset(V ^ c for i, c in enumerate(cells) if last >> i & 1))


def nonserial(p, q):
    return not any(F ^ c in p and F ^ c in q and V ^ d in p and V ^ d in q
                   for c in cells for d in cells if not c & d)


@cache
def ranks(m):
    return [max((z & t).bit_count() for z in m) for t in range(64)]


@cache
def compatible(p, q):
    r, s = ranks(p), ranks(q)
    plus, minus = [], []
    for h in range(64):
        if abs(r[h] - s[h]) > 1:
            return False
        if r[h] > s[h]:
            plus.append(h)
        elif r[h] < s[h]:
            minus.append(h)
    return not any(a & b in (a, b) for a in plus for b in minus)


@cache
def forced(p, q):
    """Four-sets forced bases from contractions by X and Y."""
    out = {X | t for t in p} | {Y | t for t in q}
    for t in p ^ q:
        other = q if t in p else p
        for u in other:
            if (t & u).bit_count() == 2:
                out.add(t | u)
                out.add(X | Y | (t & u))
    return out


def crosses(p, q, u, w):
    common = forced(p, u) & forced(q, w)
    level = {F | X}
    for _ in range(4):
        level = {t ^ a ^ b for t in level for a in bits(t & (F | X))
                 for b in bits((V | Y) & ~t) if t ^ a ^ b in common}
    return bool(level)


def main():
    mats = [bases(g) for g in basis_graphs()]
    bad = [(p, q) for p in mats for q in mats if nonserial(p, q)]

    # Compare P_0 and the dual of Q_1 on triples containing c, missing a.
    def key(m):
        return frozenset(t for t in m if t & 32 and not t & 8)

    before, after = defaultdict(list), defaultdict(list)
    for p, q in bad:
        before[key(p)].append((p, q))
        after[key({R ^ t for t in q})].append((p, q))

    agreements = consistent = missing = 0
    for signature in before:
        for p, q in before[signature]:
            for u, w in after[signature]:
                agreements += 1
                if not compatible(p, u) or not compatible(q, w):
                    continue
                consistent += 1
                if not crosses(p, q, u, w):
                    missing += 1
    print("matroids", len(mats), "nonserial pairs", len(bad))
    print("agreements", agreements, "rank compatible", consistent,
          "missing path", missing)
    if missing:
        raise RuntimeError("Unresolved transition")


if __name__ == "__main__":
    main()
