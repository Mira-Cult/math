"""Replay the response intervals in binary-lower.md and alphabet-lower.md."""

from itertools import accumulate, pairwise

from check_examples import word
from product_separator import below


def instance(s, t):
    """Bit-mask order with the full letter s-1. Use bit 0 for each special guard."""
    d, k = 2*t+1, 4*t+1
    filler = (0,)*(4*t-3) if s == 2 else word(t, s-1)
    p = len(filler) + 3
    c = 4 if s == 2 else s + 3
    length = d*p + 3
    cycle = t*t if s == 2 else length//(4*c)
    rounds = t*cycle
    pad = 8*rounds+32 if s == 2 else 4*c*(rounds+1)

    def build(guards):
        body = []
        for i, guard in enumerate(guards):
            if i:
                body.extend(filler)
            body.extend((guard, s-1, guard))
        return (0,)*pad + tuple(body) + (0,)*pad

    lower = build([int(i in (0, d)) for i in range(d+1)])
    upper = build([int(i % 2 == 0) for i in range(d+k+1)])

    def accepts(w):
        if s == 2:
            if sum(w) > 2*(d+k)+3:
                return True
            marks = [i for i, a in enumerate(lower[pad:-pad]) if a]
            return any(all(w[i+j] for j in marks) for i in range(len(w)-length+1))
        centers = [i for i, a in enumerate(w) if a == s-1]
        if len(centers) > d+k+1:
            return True
        guarded = {i for i in centers
                   if 0 < i < len(w)-1 and w[i-1] & w[i+1] & 1}
        ends = guarded
        for _ in range(d):
            ends = {j for i in ends for j in centers
                    if j >= i+3 and w[i+2:j-1]+(s,) >= filler+(s,)}
        return bool(ends & guarded)

    assert accepts(lower) and not accepts(upper)

    def row_bounds(r):
        # Zero-based indices. A one-based cut at C becomes x < C.
        b = 2*(r//cycle)
        left = pad-2*c-c*r
        switch = pad+length-2*c-c*(r % cycle)
        right = len(lower)-r
        f = [x+p*(0 if x < left else b if x < switch else b+1 if x < right else k)
             for x in range(len(lower))]
        g = [len(upper)-1-y for y in reversed(f)]
        return f, g

    return lower, upper, rounds, row_bounds


def columns(u, v, f, g):
    """Extreme rows at each column, intersecting the intervals with label inclusion."""
    left = right = 0
    low, high = [], []
    for y, b in enumerate(v):
        while left < len(u) and g[left] < y:
            left += 1
        while right < len(u) and f[right] <= y:
            right += 1
        i, j = left, right-1
        while i <= j and not below(u[i], b):
            i += 1
        while j >= i and not below(u[j], b):
            j -= 1
        assert i <= j
        low.append(i)
        high.append(j)
    return low, high


def responses(old, new):
    """For each possible challenge, check availability on the requested side."""
    a, b = old
    low, high = new
    assert all(x < y for x, y in zip(accumulate(a, max), low[1:]))
    assert all(x > y for x, y in zip(accumulate(reversed(b), min), high[-2::-1]))


def check(s, t):
    u, v, rounds, row_bounds = instance(s, t)
    old = None
    for r in range(rounds):
        f, g = rows = row_bounds(r)
        assert all(i < j for i, j in pairwise(f))
        assert all(0 <= i <= j < len(v) and below(a, v[i]) and below(a, v[j])
                   for a, i, j in zip(u, f, g, strict=True))
        cols = columns(u, v, f, g)
        if old is not None:
            prev_rows, prev_cols = old
            # Intervals shrink and the label test stays fixed. Equality can be copied.
            assert all(i <= j for i, j in zip(prev_rows[0], f, strict=True))
            assert all(i >= j for i, j in zip(prev_rows[1], g, strict=True))
            responses(prev_rows, rows)
            responses(prev_cols, cols)
        old = rows, cols
    print(f"s={s} t={t} lengths={len(u)},{len(v)} rounds={rounds}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for example in ((2, 2), (2, 4), (2, 6), (4, 4), (4, 6), (8, 4)):
        check(*example)
