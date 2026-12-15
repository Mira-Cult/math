"""Check the elementary enclosures in crossings.md via exact rationals."""
from math import comb
from slope_bound import I, Q, X, iv, pi, sqrt, trig


COEFFS = (156, 685, -1135, 3580, -2262)


def product(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def quartic_check():
    r = [0] * 5
    for j, val in enumerate(COEFFS):
        for a in range(j+1):
            for b in range(5-j):
                r[a+b] += val * (-1)**a * comb(j, a) * comb(4-j, b)
    poly = product(product(r, r), [63**2, 0, 90000, 0, 60000, 0, 10000])
    for j in range(9):
        poly[j] -= 63000**2 * comb(8, j)
    # Coefficients after t = (i+(i+1)x)/(8(1+x)) and clearing denominators.
    n = len(poly) - 1
    values = []
    for i in range(8):
        row = [0] * (n+1)
        for j, value in enumerate(poly):
            for a in range(j+1):
                for b in range(n-j+1):
                    row[a+b] += (value * 8**(n-j) * comb(j, a)
                                 * i**(j-a) * (i+1)**a * comb(n-j, b))
        values.extend(row)
    if min(values) != 71936631698144371776:
        raise ArithmeticError("polynomial coefficient mismatch")
    print("Minimum integer coefficient", min(values))


def log_bound(b):
    z = (b - 1) / (b + 1)
    if not 0 < z.lo <= z.hi < 1:
        raise ValueError(z)
    tail = 2 * z.hi**43 / (43 * (1 - z.hi**2))
    v = 2 * sum(z**j / j for j in range(1, 42, 2)) + I(Q(0), tail)
    scale = 10**15
    return I(Q(int(v.lo * scale), scale), Q(1 + int(v.hi * scale), scale))


def moments(a):
    b = sqrt(a)
    tau = Q(1, a-1)
    def integral(k):
        if k == -1:
            return log_bound(b)
        h = k + 1
        power = b**h if h > 0 else 1 / b**(-h)
        return (power - 1) / h
    powers = {k: integral(k) for k in range(-6, 5)}
    return [sqrt(2)**(k + 1) * sum(
        (-1)**j * comb(2*k, j) * (
            (1 + tau) * powers[j-k-2] - tau * powers[j-k]
        ) for j in range(2*k+1)
    ) for k in range(5)]


def crossings(rho, gamma, a0, d0):
    tau = Q(1, gamma-1)
    q = sqrt(2)*(sqrt(gamma)+1/sqrt(gamma)-2)
    def kernel(x):
        base = x * (x + 4*sqrt(2))
        return 4 / (base * sqrt(base))
    K = sum(Q(c,1000) * kernel(q + Q(21*j,50)) for j,c in enumerate(COEFFS))
    m = [x+y for x,y in zip(moments(2), moments(gamma), strict=True)]
    def centered(k):
        return sum(comb(k,j) * d0**(k-j) * (-1)**j * m[j]
                   for j in range(k+1))
    H = (2+tau) * (d0-trig(iv(d0), 1)) + centered(2)/2 - centered(4)/24
    p = (2+tau) * (1-trig(iv(d0), 0)) + centered(1) - centered(3)/6
    b = H - p*d0
    v = 1+tau-tau*X(a0, gamma) - p*(1-X(a0,1)) + rho*(K-b)/pi
    d = p-tau*sqrt((gamma-a0)/(1-a0))
    return p,b,K,v,d


quartic_check()
cases = [
    ((Q(1), Q(6), Q('0.506'), Q('0.5575')),
     [('0.66693','0.66694'),('-0.22062','-0.22061'),('0.10584','0.10585'),
      ('0.747890','0.747891'),('-0.00005','-0.00004')]),
    ((Q(8,9), Q(27,5), Q('0.525'), Q('0.587')),
     [('0.72798','0.72799'),('-0.25638','-0.25637'),('0.12606','0.12607'),
      ('0.735299','0.735300'),('-0.00012','-0.00011')]),
]

for inputs, enclosures in cases:
    for value, limits in zip(crossings(*inputs), enclosures, strict=True):
        value.check(*limits)
