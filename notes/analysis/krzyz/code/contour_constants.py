"""Optional exact replay of the rounded bounds in abel-contour.md.

All input decimals denote rationals. No part of this check tests the
analytic inequalities from which the expressions arise.
"""

from fractions import Fraction as Q
from math import factorial, isqrt


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def root(x, upper=False):
    """Round sqrt(x) down or strictly up in units of 10**-12."""
    x = Q(x)
    unit = 10**12
    n = isqrt(x.numerator * unit**2 // x.denominator)
    return Q(n + int(upper), unit)


def atanh(x, upper=False):
    require(0 <= x < 1, "atanh argument")
    partial = sum(x**(2*j+1) / (2*j+1) for j in range(20))
    return partial + (x**41 / (41 * (1-x*x)) if upper else 0)


def log_lower(x):
    return 2 * atanh((x-1) / (x+1))


def atan_reciprocal(m, terms):
    return sum(Q((-1)**j, (2*j+1)*m**(2*j+1)) for j in range(terms))


pi_lo, pi_hi = Q("3.14159"), Q("3.14160")
e_lo, e_hi = Q("2.71828"), Q("2.71829")
cut = Q("7.5")


def constants():
    # Machin's identity and alternating sums. See also abel.md.
    a = atan_reciprocal
    require(pi_lo < 16*a(5, 8) - 4*a(239, 7), "pi lower")
    require(pi_hi > 16*a(5, 7) - 4*a(239, 8), "pi upper")
    series = sum(Q(1, factorial(j)) for j in range(13))
    require(e_lo < series < series + Q(2, factorial(13)) < e_hi, "e")


def correction():
    r_hi = 1 + pi_hi/2
    area = 2*log_lower(pi_lo/r_hi) - 1 + log_lower(Q(2))
    extra = 1/r_hi**2 - 1/(4*pi_lo**2)
    require(min(area, extra) > 0, "positive contributions")
    total = 2*area/root(pi_hi+4, True) + 2*extra/root(2*pi_hi+4, True)
    require(total > Q("0.14"), "correction in (2)")


def check_f(b_lo, b_hi, values):
    """Check both displayed intermediate bounds and the last lower bound."""
    factor, a, c, d, h, goal = map(Q, values)
    require(factor <= b_lo+4, "F factor")
    require(atanh(root(1-pi_hi/b_lo)) > a, "first atanh")
    u_hi = root((b_hi-pi_lo)/(b_lo+4), True)
    require(atanh(u_hi, True) < c, "second atanh")
    require(root(b_hi, True) < d and root(b_lo+4) > h, "F roots")
    require(factor*(a/d - c/h) > goal, "F lower bound")


def rays():
    # The estimates on [2*pi, cut] take their worst values at cut.
    gain = 3*root(3)*e_lo / (2*root(cut+4, True))
    cost = 2*(cut+4)*root((cut-2*pi_lo)**3, True) / (2*pi_lo+4)
    require(gain > 2 and cost < Q("3.1"), "first part of next period")
    c_lo, c_hi = (e_lo + 1/e_hi)/2, (e_hi + 1/e_lo)/2
    right = root(pi_hi, True) * (c_hi + (e_hi-1-c_lo)/root(2))
    factor = 1 - 2/(pi_lo+4)**2 - 1/(2*(cut-pi_hi)**2)
    left = 2*c_lo*factor/root(pi_hi+4, True)
    require(right < Q("2.96") and left > Q("1.07"), "rays")
    require(Q("0.14") + Q("1.76") + Q("1.07") - Q("2.96") == Q("0.01"),
            "final margin")


if __name__ == "__main__":
    constants()
    correction()
    check_f(2*pi_lo, 2*pi_hi, ("10.28", ".8813", ".6225", "2.5067", "3.2067", "1.6"))
    check_f(cut, cut, ("11.5", "1.0016", ".7180", "2.7387", "3.3911", "1.76"))
    rays()
    print("Contour constants verified. The final margin exceeds 1/100.")
