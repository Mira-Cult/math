"""Check the last boundary contact argument in alphabet-upper.md.

No use of the separator path, ordinary rank equivalence, F semantics or
product decomposition is assumed. Sources may be arbitrary on the low sides.
"""

import itertools
from collections import Counter
from functools import lru_cache
from random import Random


@lru_cache(None)
def advance(mask, a, b, q):
    # Sets of states (number of completed binary arches, remaining singleton
    # or empty alphabet). The rich state 3q is absorbing.
    assert a <= b
    out = mask & (1 << (3 * q))
    for i in range(3 * q):
        if mask >> i & 1:
            blocks, last = divmod(i, 3)
            for x in range(a, b + 1):
                j = 3 * (blocks + 1) if last and last != x + 1 else 3 * blocks + x + 1
                out |= 1 << j
    return out


def virtual(runs, low, q):
    # low=0 for lower, low=1 for upper. Internal stars only.
    a = [None]
    stars = {}
    for z, length in runs:
        cutoff = (4 if z == low else 16) * q
        if length >= cutoff:
            stars[len(a) - 1 + cutoff // 2] = z
        a.extend([z] * min(length, cutoff))
    return a, stars


def previous_boundaries(a, stars, low):
    g = 0
    cuts = []
    for i in range(len(a)):
        if stars.get(i) == low:
            g = i
        cuts.append(g)
    return cuts


def check(q, lo, hi, initial, cnt):
    A, U = virtual(lo, 0, q)
    B, V = virtual(hi, 1, q)
    m, n = len(A) - 1, len(B) - 1
    G = previous_boundaries(A, U, 0)
    H = previous_boundaries(B, V, 1)
    # For each cut, all reachable richness states and all possible sides of
    # last strip-boundary contact. 1=lower row, 2=upper column.
    flags = []
    sides = []
    for x in range(m + 1):
        fl = []
        sd = []
        for y in range(n + 1):
            f = int((x, y) in initial)
            d = 0
            if x and y and A[x] <= B[y]:
                f |= advance(flags[x - 1][y - 1], A[x], B[y], q)
                d |= sides[x - 1][y - 1]
            if x and y in V and A[x] <= V[y]:
                f |= advance(flags[x - 1][y], A[x], V[y], q)
                d |= sides[x - 1][y]
            if y and x in U and U[x] <= B[y]:
                f |= advance(fl[y - 1], U[x], B[y], q)
                d |= sd[y - 1]
            if f:
                if x == G[x] or y == H[y]:
                    d = (x == G[x]) + 2 * (y == H[y])
                assert d
            fl.append(f)
            sd.append(d)
        flags.append(fl)
        sides.append(sd)
    cnt["rectangles"] += 1
    cnt["cuts"] += (m + 1) * (n + 1)

    def complement(a):
        return [None] + [1 - x for x in a[1:]]

    D, C = complement(B), complement(A)

    def trace(L, R, x, y, g, min_reached):
        i = L.index(1, g + 1)
        j = y - x + i
        assert i < x and 0 < j <= y and R[j]
        a = L[i : x + 1]
        b = R[j : y + 1]
        assert all(z <= w for z, w in zip(a, b, strict=True))
        assert sum(b) - sum(a) < 2 * q
        assert 1 + sum(z != w for z, w in itertools.pairwise(a)) < 2 * q
        assert 1 + sum(z != w for z, w in itertools.pairwise(b)) < 2 * q
        cnt["diagonal"] += 1
        if g:
            t = min_reached()
            assert t < j and sum(R[t + 1 : j + 1]) <= 2 * q
            cnt["internal"] += 1
            if sum(R[t + 1 : j + 1]) == 2 * q:
                cnt["exact_2q"] += 1

    for x in range(m + 1):
        for y in range(n + 1):
            f = flags[x][y]
            if not f:
                continue
            cnt["reachable"] += 1
            if f >> (3 * q):
                cnt["rich"] += 1
                if f != 1 << (3 * q):
                    cnt["both_choices"] += 1
                continue
            cnt["thin_only"] += 1
            if min(x - G[x], y - H[y]) <= 4 * q:
                continue
            cnt["tested"] += 1
            d = sides[x][y]
            if d & 1:
                trace(
                    A,
                    B,
                    x,
                    y,
                    G[x],
                    lambda row=G[x]: next(j for j, z in enumerate(flags[row]) if z),
                )
            if d & 2:
                trace(
                    D,
                    C,
                    y,
                    x,
                    H[y],
                    lambda col=H[y]: next(i for i, z in enumerate(flags) if z[col]),
                )
    return m, n


def main():
    random = Random(262)
    cnt = Counter()

    def sample(q):
        first = random.randrange(2)
        return [
            (
                (i + first) % 2,
                random.choice(
                    (1, 2, 3, 3 * q, 4 * q, random.randrange(1, 5 * q), 17 * q)
                ),
            )
            for i in range(random.randrange(5, 12))
        ]

    for q in (1, 2, 3, 4, 5, 6):
        pairs = []
        for first in (0, 1):
            for nruns in (4, 7, 12):
                runs = [
                    ((i + first) % 2, (4 * q if i == 0 else random.randrange(1, 4 * q)))
                    for i in range(nruns)
                ]
                pairs.append((runs, runs))
        # Test high clusters close to the first-2q threshold.
        for hlen in (2 * q - 1, 2 * q):
            lo = [(0, 4 * q), (1, 1), (0, 4 * q - 1)]
            hi = [(1, hlen), (0, 2 * q), (1, 1), (0, 4 * q - 1)]
            pairs.append((lo, hi))
        for _ in range(24):
            pairs.append((sample(q), sample(q)))
        for lo, hi in pairs:
            m, n = check(q, lo, hi, {(0, 0)}, cnt)
            starts = (
                {(0, 0)}
                | {(0, random.randrange(n)) for _ in range(4)}
                | {(random.randrange(m), 0) for _ in range(4)}
            )
            check(q, lo, hi, starts, cnt)
    print(dict(cnt))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
