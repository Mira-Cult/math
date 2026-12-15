"""Exact scalar bounds for QUARTER.md using only rational arithmetic."""
from fractions import Fraction as Q
from math import factorial


def poly(x, degree=5):
    return sum(x**j / factorial(j) for j in range(degree + 1))


def check(a, b, third=False):
    """a <= t <= b, p <= (1-t)/2 <= P."""
    p, P = (1-b)/2, (1-a)/2
    q, R = 1-P, 1-p
    K = 6
    tail = Q(2, 2*K+1)
    terms = range(1, K+1)

    def low(z, Z):
        # Lower bound on C for any argument between z and Z.
        slope = sum((1-2*(z+a)/(3*(n+Z)))/n**2 for n in terms) + tail
        return poly(-Z*(Z-a)*slope/2)

    lower = low(p, P)
    slope = sum(1/(n+P)**2 for n in terms) + 1/(K+1+P)
    upper = poly(-p*(p-b)*slope/2, 6)
    assert Q(4, 5) <= lower <= upper <= 1

    # Positive top. F1 and F2 / F1 in the proof.
    A = (p+1)/(2*p+1)
    B = (P+2)/(2*P+2)
    assert B >= A
    log_lo, log_hi = Q("0.28808"), Q("0.28809")
    first = upper*(1-A*upper)*poly(-P*log_hi)/(1+P)
    ratio = 2/(2+p)*(1-B*lower)/(1-A*lower)
    gain = 2*first/(1+ratio)
    assert 0 < gain < 1

    # Negative top. u to U for (n-1)t and z to Z for nt.
    if third:
        assert a == b == Q(1, 5)
        u = U = 3*a
        z = Z = 4*a
        weight = Q(1, 10)
    else:
        u, U, z, Z, weight = p, P, q, R, P
    J = sum(1/(n*(n+u+a)) for n in terms) + tail
    H = poly(-U*b*J)
    I = (1-(1-poly(-(1-b)*Q("0.69314"), 6))/(2+U))/(1+u)
    box = (H*poly(z*Q("0.40506"))
           - Z*poly(-z*log_lo, 6)*I
           + z*log_lo*(1-b*log_lo/2)*poly(-U*log_hi))
    loss = 1-low(u, U)*box
    assert 0 < loss < 1
    return R*(1-gain)/2 + weight*loss


if __name__ == "__main__":
    three = check(Q(1, 5), Q(1, 5), third=True)
    parts = 40
    rest = [check(Q(i, 7*parts), Q(i+1, 7*parts)) for i in range(parts)]
    levels = [three, max(rest)]
    assert max(levels) < Q("0.2498")
    print(parts, *(-(-s*10**8 // 1) for s in levels))
