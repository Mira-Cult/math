"""Integer and rational entropy certificates for k-regular linear incidence."""
from fractions import Fraction as F
from math import comb

K = 17
UNIT = 10**6

# Positive weights for the predictors. Normalization is unnecessary.
PRIOR = {
    8: [1137, 9785, 37348, 83101, 119279, 116117, 80944, 52289, 500000],
    9: [598, 5716, 24509, 62129, 103241, 118006, 95321, 56973, 33507, 500000],
    10: [312, 3283, 15649, 44621, 84602, 112128, 106460, 73503, 38502,
         20939, 500000],
    11: [162, 1856, 9741, 30903, 65977, 99889, 110105, 89422, 53941,
         25184, 12821, 500000],
}

# (largest k covered, x, b, zeta, w1, w2).
LOCAL = {
    8: [(12, 7, 8, 17, 8, 3), (16, 3, 9, 20, 9, 4)],
    9: [(11, 4, 3, 7, 3, 1), (14, 3, 5, 11, 5, 2), (16, 4, 12, 28, 12, 5)],
    10: [(10, 5, 5, 7, 3, 1), (12, 5, 5, 10, 4, 2), (14, 5, 7, 16, 7, 3),
         (16, 5, 10, 23, 10, 4)],
    11: [(10, 10, 8, 12, 5, 2), (12, 9, 7, 16, 7, 3), (13, 3, 3, 7, 3, 1),
         (14, 7, 9, 20, 9, 4), (15, 6, 9, 21, 9, 4), (16, 3, 5, 12, 5, 2)],
}


def require(test):
    if not test:
        raise ValueError("invalid certificate")


def local(r):
    count = 0
    for k in range(9, K):
        _, x, b, zeta, w1, w2 = next(v for v in LOCAL[r] if v[0] >= k)
        require(x + b > 0 and min(x, zeta, w1, w2, b - w1, b - w2) >= 0)
        w = (0, w1, w2) + (0,) * k
        for h in range(k + 1):
            total = k * x + (k - h) * w[h] + h * w[h - 1]
            require(total >= 0)
            for j in range(k - h + 1):
                n = h + j
                if n:
                    v = x * (k - 2 * n) + (k - n) * w[n] - r * n * w[n - 1]
                    if n == 1:
                        v -= zeta * (2 * (r - 1) if h else r - 2)
                    else:
                        v += b * (r * (h * (j == 0) + (j == 1)) - h)
                        v += 2 * j * zeta
                    total += comb(k - h, j) * v
                require(total >= 0)
                count += 1
    return count


def partial(x):
    return 2 * sum(x**j / j for j in (1, 3, 5, 7))


def loss(p, upper):
    require(0 < p <= 1)
    d = 0
    while 2 * p < 1:
        p *= 2
        d += 1
    val = d * partial(F(1, 3)) + partial((1 - p) / (1 + p))
    return (val * UNIT) // 1 + ((d + 1) * 13 + 1 if upper else 0)


def binary(a, b, upper):
    return a * loss(a / (a + b), upper) + b * loss(b / (a + b), upper)


def lower(r):
    p = F(17, 20)
    q = p**(r - 1)
    a = p * (1 - q)**K
    lost = K * q * (r - 1) * (1 - q)**(K - 1) / 2
    gap = sum((3 - j) * comb(K, j) * q**j * (1 - q)**(K - j) for j in range(3))
    b = (1 - p) * (gap + lost) / 3
    return binary(p, 1 - p, False) - binary(a, b, True)


def max_cdf(r, j):
    # Integral of the Kth power of the Bin(r-1,t) CDF at j.
    poly = [1]
    for _ in range(K):
        terms = [0] * (len(poly) + j)
        for d, value in enumerate(poly):
            for a in range(j + 1):
                terms[d + a] += value * comb(r - 1, a)
        poly = terms
    degree = K * (r - 1)
    return sum(F(v, (degree + 1) * comb(degree, d)) for d, v in enumerate(poly))


def upper(r):
    prior = PRIOR[r]
    require(len(prior) == r + 1 and min(prior) > 0)
    cost = [[0] * (r + 1) for _ in range(2)]
    last = 0
    for j in range(r):
        cdf = max_cdf(r, j)
        for s in range(j + 1):
            ways = [comb(l, s) * comb(r - l, j - s) for l in range(r + 1)]
            weights = [a * b for a, b in zip(ways, prior)]
            prob = F(sum((l - s) * w for l, w in enumerate(weights)), (r - j) * sum(weights))
            for side in (False, True):
                yes, no = loss(prob, side), loss(1 - prob, side)
                for l in range(r + 1):
                    net = (l - s) * yes + (r - j - l + s) * no
                    cost[side][l] += (cdf - last) * ways[l] * net / (comb(r, j) * (r - j))
        last = cdf
    require(last == 1 and cost[1][-1] <= max(cost[0][:-1]))
    return (cost[1][-1] + max(cost[1][:-1])) / 2


def main():
    for r in (8, 9, 10, 11):
        low, high = lower(r), upper(r)
        require(low > high)
        print(f"r={r}, truncations={local(r)}, lower >= {low // 1}, upper <= {-(-high // 1)} millionths")


if __name__ == "__main__":
    main()
