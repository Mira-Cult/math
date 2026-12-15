"""Exact rational checks for the projection entropy bounds. Python 3.11+."""
from fractions import Fraction as Q
from functools import cache

SCALE = 2**52
# (c, kappa) in thousandths. We use 1.618 as a lower bound for phi.
ANCHORS = [(175, 100), (225, 71), (300, 40), (400, 17)]
PHI_LO = Q(1618, 1000)
LAMBDA_HI = Q(236068, 10**6)


def require(test):
    if not test:
        raise ValueError("certificate check failed")


def log_unit(n, d):
    """Lower bound for SCALE * log(n / d) with error at most 17."""
    require(d <= n <= 2 * d and d > 0)
    a, b = n - d, n + d
    return sum((2 * SCALE * a**i) // (i * b**i) for i in range(1, 33, 2))


LOG2 = log_unit(2, 1)


def negative_log(n, d):
    """Enclose -SCALE * log(n / d)."""
    require(0 < n < d)
    k = d.bit_length() - n.bit_length()
    if (n << k) > d:
        k -= 1
    lo = k * LOG2 + log_unit(d, n << k)
    return lo, lo + 17 * (k + 1)


@cache
def entropy(x):
    """Enclose SCALE * binary entropy(x) in nats."""
    n, d = x.numerator, x.denominator
    a, b = negative_log(n, d)
    c, e = negative_log(d - n, d)
    return (a * n + c * (d - n)) // d, (b * n + e * (d - n) + d - 1) // d


def defect_upper(x, y):
    return x * entropy(y)[1] + y * entropy(x)[1] - entropy(x * y)[0]


def certify_rectangle(a, b, c, d):
    x_lo = min(a * entropy(a)[0], b * entropy(b)[0])
    y_lo = min(entropy(c)[0], entropy(d)[0])
    upper = max(defect_upper(x, y) for x in (a, b) for y in (c, d))
    upper += SCALE * ((b - a)**2 * d / (1 - b) + (d - c)**2 * b / (1 - d)) / 8
    for rate, cost in ANCHORS:
        x = PHI_LO * cost * x_lo
        y = rate * y_lo
        if y >= x:
            if 1000 * upper > x + y:
                return False
        elif (1000 * upper)**2 > 4 * x * y:
            return False
    return True


def check_scalars():
    require(2 * SCALE * 9 < 8 * 33 * 3**33)  # scaled tail after degree 31 < 1
    require(2 * PHI_LO - 3 < LAMBDA_HI)
    require((2 * PHI_LO - 1)**2 < 5 < (LAMBDA_HI + 2)**2)
    tail_bound = Q(112, 1000)
    d_hi = 2 - PHI_LO
    require(Q(1, 13) * SCALE < tail_bound * LOG2)
    require(2 < 18 * (1 - Q(1, 2**18)) * tail_bound)
    require(d_hi / 4 < tail_bound)
    for rate, cost in ANCHORS:
        require(d_hi * tail_bound < 4 * PHI_LO * rate * cost / 10**6)
    right = [1 - Q(1, 2**k) for k in range(2, 19)]
    xs = [Q(1, 2**k) for k in range(13, 0, -1)] + right
    ys = [Q(1, 4), Q(1, 2)] + right
    stack = [(a, b, c, d, 0) for a, b in zip(xs, xs[1:]) for c, d in zip(ys, ys[1:])]
    leaves = depth = 0
    while stack:
        a, b, c, d, k = stack.pop()
        if certify_rectangle(a, b, c, d):
            leaves += 1
            depth = max(depth, k)
        else:
            require(k < 8)
            u, v = (a + b) / 2, (c + d) / 2
            for X, Y in ((a, u), (u, b)):
                for Z, W in ((c, v), (v, d)):
                    stack.append((X, Y, Z, W, k + 1))
    print("Verified", len(ANCHORS), "anchors on", leaves, "rectangles at depth <=", depth)


def credit(s):
    return max(Q(25, 2) - 5 * s, Q(19, 6) - s, (Q(9, 2) - s) * Q(3, 11))


def ratio(s):
    return (s - credit(s)) / 8


def kappa(c):
    x, y = Q(0), LAMBDA_HI
    for rate, cost in ANCHORS:
        u, v = Q(rate, 1000), Q(cost, 1000)
        if c <= u:
            return y + (v - y) * (c - x) / (u - x)
        x, y = u, v
    return y


def check_chords():
    breaks = [Q(25, 12), Q(9, 4), Q(23, 10), Q(7, 3), Q(12, 5),
              Q(5, 2), Q(8, 3), Q(3), Q(4), Q(9, 2)]
    smallest = Q(1)
    for left, right in zip(breaks, breaks[1:]):
        lo, hi = ratio(left), ratio(right) / (1 - ratio(right))
        b = (kappa(hi) - kappa(lo)) / (hi - lo)
        a = kappa(lo) - b * lo
        require(-1 <= b <= 0 and 0 <= a <= LAMBDA_HI)
        for rate, cost in ANCHORS:
            c = Q(rate, 1000)
            if lo <= c <= hi:
                require(kappa(c) <= a + b * c)
        for s in (left, right):
            x = credit(s)
            A, B = (s - x) / (15 - s), (1 + x) / (15 - s)
            F = B * (1 + A * (1 + b)) - b * A - (LAMBDA_HI + a) / 2
            F -= (LAMBDA_HI - a) * (B**2 / 2 + A**2 / 6)
            smallest = min(smallest, F)
    require(smallest > Q(36, 10**5))
    print("Verified", len(breaks) - 1, "chords; minimum slack", smallest)


if __name__ == "__main__":
    check_scalars()
    check_chords()
