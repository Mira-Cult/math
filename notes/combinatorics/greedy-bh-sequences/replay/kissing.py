"""Exact scalar inequalities in the cross-polytope code bound."""

from fractions import Fraction as F
from math import factorial


def exp_lower(x):
    return sum(x**j / factorial(j) for j in range(12))


e = exp_lower(F(1))
b = F(19, 41)
cs = exp_lower(F(19, 30))
r = F(8, 3)
p = F(16, 5)
q = F(47, 5)
A, B, C, D = (F(n, 10000) for n in (10462, 3489, 1000, 589))


def u(x):
    return x**3 / (1 + x * x) ** 2


def symmetric(z, v):
    return (v * u(z / v) + u(z * v) / v) / 2


def initial(z):
    total = B * symmetric(z, p) + C * symmetric(z, q)
    total += D * (r - 1) * sum(symmetric(z, q * r**j) / r**j for j in range(1, 19))
    return A * cs * z**3 / (z * z + b) ** 2 + e * total


def tail(z):
    return e * D * (r - 1) * q / 2 * sum(u(z / r**j) for j in range(-9, 7))


def check():
    assert A + B + C + D == F(1554, 1000)
    assert q * r**10 < 2**18 and r < 4
    target = F(10001, 10000)
    step = F(1, 128)
    assert 1 + F(3, 4) * step**2 * (1 + step) ** 3 < target
    for f, n in ((initial, 18), (tail, 2)):
        values = [f(2**k * (1 + j * step)) for k in range(n) for j in range(128)]
        values.append(f(F(2**n)))
        assert min(values) > target
        print(
            f.__name__,
            len(values),
            "nodes, lower bound times 10^8",
            int(min(values) * 10**8),
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()
