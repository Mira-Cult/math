"""Exact finite inequalities for the central Abel integral, CPython 3.11+."""
from bisect import bisect_left, bisect_right
from fractions import Fraction as Q
from math import factorial, isqrt

N, LAST = 256, 42000
S, W, U = 10**6, 10**8, 10**8
PI_LO, PI_HI = Q(314159265358, 10**11), Q(314159265360, 10**11)
R_LO, R_HI = 1 + PI_LO/2, 1 + PI_HI/2
DELTA_LO, DELTA_HI = PI_LO/N, PI_HI/N
EPS = Q(1, 10**9)


def check(ok):
    if not ok:
        raise ArithmeticError("failed Abel enclosure")


def atan_sum(m, count):
    return sum(Q((-1)**j, (2*j+1)*m**(2*j+1)) for j in range(count))


def constants():
    check(PI_LO < 16*atan_sum(5, 10) - 4*atan_sum(239, 9))
    check(PI_HI > 16*atan_sum(5, 9) - 4*atan_sum(239, 10))
    check(LAST*DELTA_LO > 512)
    check(Q(4**25, factorial(25)) < EPS)
    check(2*Q(5, 2)**13/factorial(26) < EPS)
    check(Q(5, 2)/(27*28) < Q(1, 2))
    h, l = hyperbolic(Q(31, 20)**2)
    check(h+EPS < Q(5, 2) and h-l-EPS > 1)


def hyperbolic(z):
    """Truncations of H(z)=cosh(sqrt z) and L(z)=sinh(sqrt z)/sqrt z."""
    return tuple(sum(z**k/factorial(2*k+d) for k in range(13)) for d in (0, 1))


def floor(q):
    return q.numerator // q.denominator


def ceil(q):
    return -floor(-q)


def samples():
    """Enclose (t,p(t)) in units of 1/U along the positive half-period."""
    table = [hyperbolic(Q(i, 512)) for i in range(1281)]
    c = [h-l for h, l in table]
    check(all(x < y for x, y in zip(c, c[1:])))
    for j in range(1609):
        x = Q(j, 512)
        check(x < PI_LO)
        sin, cos = (sum((-1)**k*x**(2*k+d)/factorial(2*k+d)
                        for k in range(13-d)) for d in (1, 0))
        sl, sh = max(0, sin-EPS), sin+EPS
        cl, ch = cos-EPS, cos+EPS
        if 2*x < PI_LO:
            i = max(0, bisect_right(c, cl-EPS) - 1)
            k = bisect_left(c, ch+EPS)
            check(i <= k < len(table))
            hl, ll = table[i]
            hh, lh = table[k]
            tl, th = x+sl/(lh+EPS), x+sh/ll
            pl, ph = sl*hl, sh*(hh+EPS)
        else:
            check(2*x > PI_HI and sl > 0 and 1+cl >= 0)
            tl, th = x+(1+cl)/sh, x+(1+ch)/sl
            pl, ph = sl, sh
        yield floor(U*tl), ceil(U*th), floor(U*pl), ceil(U*ph)
    yield floor(U*R_LO), ceil(U*R_HI), U, U
    yield floor(U*PI_LO), ceil(U*PI_HI), 0, 0


def p_upper():
    grid = list(samples())
    upper = [0]*(2*N)
    for i in range(N+1):
        yl, yh = floor(U*i*DELTA_LO), ceil(U*i*DELTA_HI)
        lo, hi = -3*U, 3*U
        for tl, th, pl, ph in grid:
            err = 2*max(yh-tl, th-yl)
            lo, hi = max(lo, pl-err), min(hi, ph+err)
        check(0 <= hi-lo <= U//100)
        upper[i] = Q(hi, U)
        if 0 < i < N:
            upper[2*N-i] = Q(-lo, U)
    return upper


def lower_samples(upper):
    """Lower bounds on (s-p)/(t+4), extended by zero below R."""
    for i in range(LAST+1):
        left, right = (i-1)*DELTA_LO, (i+1)*DELTA_HI
        if left <= R_HI:
            check(right <= 2*PI_LO)
            yield 0
            continue
        r = right - 2/right + 2/(3*right**3)
        numerator = 2*r/(1+r*r) - upper[i % (2*N)] - 2*DELTA_HI
        denom = 4 + (right if numerator >= 0 else left)
        value = floor(S*numerator/denom)
        yield max(0, value) if i < 2*N else value


def pack(coeffs):
    return int.from_bytes(b"".join(x.to_bytes(8, "little") for x in coeffs), "little")


def verify(g):
    """Convolution using base 2^64, with an explicit no-carry check."""
    k = [isqrt((j+1)*W**2)-isqrt(j*W**2) for j in range(LAST+1)]
    v = [x+S for x in g]
    check(len(g) == len(k) and min(v) >= 0 and min(k) >= 0)
    check(max(v)*sum(k) < 2**64)
    prod = (pack(v)*pack(k)).to_bytes(8*(2*LAST+1), "little")
    err, offset = 0, 0
    best = (2**64, -1)
    for i in range(LAST+1):
        offset += S*k[i]
        err += abs(g[i])
        if i >= 2*N:
            raw = int.from_bytes(prod[8*i:8*i+8], "little")
            best = min(best, (raw-offset-err, i))
    check(best[0] > 0)
    print("Abel integer residual, index", *best)


if __name__ == "__main__":
    constants()
    verify(list(lower_samples(p_upper())))
