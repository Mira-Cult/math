"""Finite tangent verification for the five-occurrence sparse theorem."""

from fractions import Fraction as Q
from itertools import combinations_with_replacement, product

BLO = Q(1442, 1000)
BHI = Q(1443, 1000)
GAP = Q(1, 1000)
STEP = Q(975, 30000)
FACTOR = Q(7, 5)
SCALE = 10**5


def floor_q(x):
    return Q((x * SCALE) // 1, SCALE)


def loglo(t):
    # log2(t) = m + log2(u) with 1 <= u < 2.
    m = t.numerator.bit_length() - t.denominator.bit_length()
    if Q(2)**m > t:
        m -= 1
    u = t / Q(2)**m
    z = (u - 1) / (u + 1)
    return m + floor_q(2 * BLO * (z + z**3 / 3 + z**5 / 5))


def bonus_hi(c, d):
    # d log2((1 + 2^(c/d))/2) = c - d + d log2(1 + 2^(-c/d)).
    n = c // d
    t = Q(693, 1000) * (c / d - n)
    u = Q(1, 2**n) / (1 + t + t**2 / 2 + t**3 / 6 + t**4 / 24)
    z = u / (2 + u)
    hi = 2 * BHI * (z + z**3 / 3 + z**5 / (5 * (1-z**2)))
    return -floor_q(-(c - d + d * hi))


def check_pattern(ns):
    r = [n * STEP for n in ns if n]
    cost = sum(FACTOR * Q(501,1000) * STEP /
               ((4*n if n else 1) * (1 - n*STEP) * (1 - (n+1)*STEP))
               for n in ns)
    d = [FACTOR * p for p in r]
    a = [v * p / (1 - p) for v, p in zip(d, r)]
    c = [v * (Q(9, 10) + 3 * p) for v, p in zip(d, r)]
    count = 0
    # Every coordinate is either outside H, in H\X, or in X.
    # Group cases by H so incoming tangents are available before use.
    for bits in product((0, 1), repeat=len(r)):
        high = tuple(i for i, chosen in enumerate(bits) if chosen)
        low = [i for i, chosen in enumerate(bits) if not chosen]
        bonus = Q(1)
        for i in low:  # d is nondecreasing
            bonus = bonus_hi(bonus, d[i])
        base = (1 + sum(c))/2 - sum(d[i] for i in low)
        incoming = {}
        for mask in range(1 << len(high)):
            count += 1
            margin = base - GAP - cost + incoming.get(mask, 0)
            if margin <= 0:
                raise ArithmeticError((ns, high, mask, margin))
            if mask == (1 << len(high)) - 1:
                if margin < bonus:
                    raise ArithmeticError((ns, high, mask, margin, bonus))
                continue
            remaining = [(1 << j, i) for j, i in enumerate(high)
                         if not (mask >> j) & 1]
            budget = sum(c[i] for _, i in remaining)
            for bit, i in remaining:
                t = margin * c[i] / (BHI * a[i] * budget)
                if not 0 < t <= 2**14:
                    raise ArithmeticError((ns, high, mask, t))
                dest = mask | bit
                incoming[dest] = (incoming.get(dest, 0) - c[i]
                                  + a[i] * (loglo(t) + BLO))
    return count


def main():
    # log(2) = 2 atanh(1/3), with a geometric tail bound.
    z = Q(1, 3)
    lo = 2 * (z + z**3 / 3 + z**5 / 5 + z**7 / 7)
    hi = lo + 2 * z**9 / (9 * (1-z**2))
    if not (lo >= Q(693, 1000) and 1/hi >= BLO and 1/lo <= BHI):
        raise ArithmeticError("logarithm bounds")
    patterns = cases = 0
    for ns in combinations_with_replacement(range(14), 5):
        if sum(ns) == 30:
            cases += check_pattern(ns)
            patterns += 1
    print(patterns, "patterns,", cases, "cases")


if __name__ == "__main__":
    main()
