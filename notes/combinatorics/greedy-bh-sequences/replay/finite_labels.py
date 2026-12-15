"""Finite estimates for FINITE_LABELS.md, with conditional.py as input."""

from fractions import Fraction as Q
from math import isqrt

from conditional import N, ROWS, SCALE, add, dot, factors, log_lower, log_upper, outer

# j0, base, subdivision K, r, upper bounds on global and block costs,
# lower bound on the volume score, tilt, deviation, moment bound, slack.
CASES = (
    (10**8, "2.915", 32, 2462, ".00248", ".00101",
     "2.4269438", ".00065", ".00068", 1, ".00001"),
    (10**9, "2.928", 80, 5886, ".00079", ".00028",
     "2.4286583", ".00020", ".00022", 1, ".00001"),
    (10**13, "2.938", 0, 524288, ".000014", ".0000035",
     "2.4298652", ".0000007", ".000013", 18, ".000001"),
)


def cells():
    columns = [factors(i) for i in range(N)]
    slices = [add(outer(v, v), outer(w, w)) for v, w in columns]
    total = list(map(sum, zip(*slices, strict=True)))
    g = dot(total, total)
    m = len(ROWS)
    weights = [Q(dot(total[j:j+m], total[j:j+m]), g) for j in range(0, m*m, m)]
    assert sum(weights) == 1 and min(weights) > Q(".000004")
    assert sum(w * log_upper(1/w)**2 for w in weights) < 1
    assert sum(w * log_upper(1/w) for w in weights) < Q(".41021146")

    before = [0] * (m*m)
    state = []
    for (v, w), s in zip(columns, slices, strict=True):
        a = dot(outer(v, v), total)
        b = dot(outer(v, w), total)
        c = dot(outer(w, w), total)
        p = a + c
        disc = (a-c)**2 + 4*b*b
        assert p == dot(s, total) > 0
        assert 964**2 * p*p <= 1000**2 * disc <= 982**2 * p*p
        left = dot(before, total)
        start = left - dot(before, before)
        assert 2*g*start >= left*(g-left)
        before = add(before, s)
        end = dot(before, total) - dot(before, before)
        state.append((p, start, end, dot(s, s)))
    assert before == total
    return g, weights, state


def score(g, state, K, r):
    """Direct log and interval sums, or the coarser midpoint correction."""
    gain = variance = Q(0)
    count = width = penalty = 0
    for i, (p, start, end, square) in enumerate(state):
        def crossing(j, s):
            # s^2 g A_i(j/s)
            return s * ((s-j)*start + j*end) + j*(s-j)*square

        if K:
            s = 1 + isqrt(4*K*K*N // ((2*i+1)*(2*N-2*i-1)))
            for j in range(s):
                den = crossing(j, s) + crossing(j+1, s) + p*s
                num = 2*g*s*s
                assert 0 < den <= num <= 2**20 * den
                low = Q(log_lower(num, den), SCALE)
                gain += Q(p, g*s) * low
                variance += Q(p, g*s) * (abs(low-Q(5, 2)) + Q(1, 10**8))**2
                width += 1 + 2*SCALE*p*s // den
        else:
            s = 1024
            edge = min(i, N-1-i)
            q = 128 if edge == 0 else 32 if edge < 8 else 4
            assert s % q == 0
            for j in range(1, 2*q, 2):
                # p_i^2 / (2 s q A_i(j/(2q)))
                penalty += 1 + SCALE * p*p * (2*q)**2 // (
                    2*s*q*g * crossing(j, 2*q)
                )
        count += s
    assert count == r
    if K:
        assert width < 30*SCALE and variance < Q(".55")
        return gain
    assert Q(penalty, SCALE) < Q(".000029")
    return Q("2.42989426") - Q(penalty, SCALE)


def logbin(x, y):
    return x * log_upper(1+y/x) + y * log_upper(1+x/y)


def main():
    g, weights, state = cells()
    for d, target, K, r, a, b, j, t, delta, v, eps in CASES:
        goal, a, b, j, t, delta, eps = map(Q, (target, a, b, j, t, delta, eps))
        assert score(g, state, K, r) > j
        assert sum(logbin(Q(3, 2)*w, Q(2*r, d)) for w in weights) < a
        assert logbin(Q(1), Q(4*r, d)) + Q(50, d) < b
        assert d*t*(delta-Q(".51")*v*t) > (22 if K else 45)
        margin = (j + Q(".05813441") - Q(".41021146") - 1 - log_upper(goal)
                  - a - b - 2*delta - eps/(1-eps) - log_upper(2/eps)/d)
        assert margin > Q(".00001")
        print("base", target, "from", d, "margin >", margin*10**8//1, "/10^8")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
