"""Rational bounds used in the third-column proof. Python 3 standard library."""

from fractions import Fraction as F
from math import comb

# Logarithm enclosures from the positive series for 2 atanh(z).
def near_log(u):
    assert 1 <= u <= 2
    z = (u-1)/(u+1)
    lo = 2*sum(z**j / j for j in range(1, 18, 2))
    return lo, lo + 2*z**19/(19*(1-z*z))

ln2lo, ln2hi = near_log(F(2))


def logarithm(x):
    assert x > 0
    j = x.numerator.bit_length() - x.denominator.bit_length()
    if F(2)**j > x:
        j -= 1
    lo, hi = near_log(x / F(2)**j)
    return lo + min(j*ln2lo, j*ln2hi), hi + max(j*ln2lo, j*ln2hi)


def entropy(x):
    q = 1-x
    a, b = logarithm(x)
    c, d = logarithm(q)
    return -x*b-q*d, -x*a-q*c


# Polynomial arithmetic in ascending monomial order.
def plus(*polys):
    out = [F()] * max(map(len, polys))
    for poly in polys:
        for i, a in enumerate(poly):
            out[i] += a
    return out


def times(left, right):
    out = [F()] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            out[i+j] += a*b
    return out


def check_sign(poly, left, right):
    # Substitute (left + right*x)/(1+x) and multiply by (1+x)^degree.
    n = len(poly)-1
    out = [F()]*(n+1)
    for j, coef in enumerate(poly):
        if not coef:
            continue
        for i in range(j+1):
            part = coef * comb(j, i) * left**(j-i) * right**i
            for k in range(n-j+1):
                out[i+k] += part * comb(n-j, k)
    if min(out) < 0:
        raise ArithmeticError((left, right, min(out)))


def upper(t):
    return F({2: 47, 3: 124, 4: 187, 5: 229, 6: 254, 7: 268, 8: 276,
              9: 280, 10: 282, 11: 283}.get(t, 284), 1000)


def pair_bound(t):
    # y=1-2x, x=2b. Bound 2[b - 2^-t + (1/2-b)^t] times log((1-x)/x).
    a = plus([F(1,2)-F(2,2**t), F(-1,2)],
             [F(2*comb(t,j), 4**t) for j in range(t+1)])
    d = [1,0,-1]
    numerator = plus(times(d, [F(2,j) if j%2 else F() for j in range(8)]),
                     [0]*9 + [F(2,9)])
    poly = plus(times(d, [upper(t)-F(47,4000), F(47,4000)]), times([-1], times(a, numerator)))
    for j in range(32):
        check_sign(poly, F(j,32), F(j+1,32))


def main():
    x, y = F(169,400), F(51,200)
    for t, val in enumerate([920, 701, 506, 350, 240], 3):
        if ((x+y)**t - x**t)/y <= F(val, 1000):
            raise ArithmeticError("secant bound")
    for delta, mass, scale in [(125, 700, 250), (150, 1000, 200)]:
        loss = F(delta, 1000)**2 * (F(500, mass-delta) + F(scale, 440))
        if loss > F(2347, 100000):
            raise ArithmeticError("comparison law")
    if not (logarithm(F(5890,4110))[0] > F(35,100)
            and logarithm(F(617,383))[0] > F(47,100)):
        raise ArithmeticError("entropy derivatives")
    if -logarithm(upper(12))[0] - 1 + F(47,2000) >= upper(12):
        raise ArithmeticError("pair tail")
    for t in range(2,12):
        pair_bound(t)
    print("Pair loss: 10 powers on 32 intervals each, and all later powers")
    # Endpoints in units of 1/10000. The last two entries use the same scale.
    rows = [(2000,2700,F(9,4),210,290), (2700,3400,F(5,2),400,570),
            (3400,4050,F(13,4),415,791), (4050,4080,F(13,4),389,806),
            (4080,4100,F(13,4),371,816), (4100,4110,F(13,4),362,821)]
    for lo, hi, k, a, b in rows:
        r = F(hi,10000)
        if a <= b*(F(10000,max(4000,lo))-2):
            raise ArithmeticError("expectation bound")
        if F(21,10)*(logarithm(k)[1]-F(47,100)) >= (
                F(35,100)+(k-1)/(1+(k-1)*r)):
            raise ArithmeticError("derivative bound")
        for pt in (lo,hi):
            p = F(pt,10000)
            q = 1-p
            for t in range(2,19):
                # At 18 use a bound valid throughout the full tail.
                term = F() if t==18 else entropy(q**t)[0]
                gain = (min(0, term-entropy(p)[1])
                        +(1-q**t)*logarithm(k)[0]-logarithm(1+(k-1)*p)[1])
                if gain-upper(t) < F(a-b*(t-2),10000):
                    raise ArithmeticError((lo, hi, pt, t))
    print("Entropy gain: 12 endpoints, powers 2 through 17 and full tail")


if __name__ == "__main__":
    main()
