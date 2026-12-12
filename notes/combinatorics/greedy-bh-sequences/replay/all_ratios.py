"""Scalar checks at positive limiting order/index ratio. Standard library only."""

from fractions import Fraction as Q
from math import isqrt
from bisect import bisect_left


S = 10**10
K = 12
T = 20
P = 300
END = 8*T
mesh = [Q(49, 50)**j for j in range(P+1)]


def up(v):
    return -(-v.numerator // v.denominator)


def root(v):
    return isqrt(v.numerator*S*S//v.denominator)+1


def make_rows():
    """Each record contributes up to and including its cutoff in x."""
    rows = []
    for i in range(END):
        row = []
        for m in range(1, K+1):
            for n in range(1, K+1):
                d = m*T
                for l in (T*n+i, T*n-i-1, i-T*n):
                    if l < d:
                        continue
                    k = bisect_left(mesh, -Q(d, l), key=lambda z: -z)
                    row.append((m, n, max(k-1, 0), root(Q(l+1, d))))
        rows.append(row)
    return rows


def hull(row):
    """Least nondecreasing concave majorant over horizontal points i^2."""
    H = []
    for i, a in enumerate(row):
        if H and H[-1][1] >= a:
            continue
        t = i*i
        while len(H) >= 2:
            k, b = H[-2]
            j, c = H[-1]
            if (c-b)*(t-j) > (a-c)*(j-k):
                break
            H.pop()
        H.append((t, a))
    return H


def bound_at(H, V):
    """Ceiling for the majorant at T^2 V/S, extended constantly on right."""
    z = T*T*V
    k = bisect_left(H, z, key=lambda pair: pair[0]*S)
    if k == len(H):
        return H[-1][1]
    j, b = H[k]
    i, a = H[k-1]
    return a - (-((b-a)*(z-i*S)) // ((j-i)*S))


def tables(a, b, rows):
    cap = up(2*(1+b)*S)
    tail = up(4*(1+b)*b**K*S)
    R = (1-a)/(1+a)
    w = {}
    for m in range(1, K+1):
        f = b**m
        rho = min(1, R/(1-f)*(1+m*(1-a)*f/(1-f)))
        for n in range(1, K+1):
            w[m, n] = up((1-a)*(1-a*a)*rho*b**(m+n-2)*S)
    data = [[0]*P for _ in range(END)] + [[cap]*P]
    roots = [root(x) for x in mesh[:-1]]
    for scores, row in zip(data, rows):
        for m, n, k, c in row:
            if k < P:
                scores[k] += (w[m, n]*c+S-1)//S
        total = 0
        for k in range(P):
            total += scores[k]
            scores[k] = min(cap, tail+(total*roots[k]+S-1)//S)
    return [hull(c) for c in zip(*data)]


def certify(a, b, rows):
    H = tables(a, b, rows)
    r, R = (1-b)/(1+b), (1-a)/(1+a)
    slope = up(S/(1-b)**2)
    expmesh = [up(S/x**2) for x in mesh[1:]]
    def F(y, log_low):
        ans = 34*S//100
        start = max(0, bisect_left(mesh, -y, key=lambda z: -z)-1)
        neglog = int(log_low*S)
        y2 = up(y*y*S)
        for k in range(start, P):
            diff = (k+1)*20203*(S//10**6)-neglog
            V = min(S//2+(diff*slope+S-1)//S,
                    (y2*expmesh[k]+2*S-1)//(2*S))
            assert V > 0
            ans = max(ans, bound_at(H[k], V))
        return ans
    if b <= Q(1, 10):
        D = 120
        score = 0
        for i in range(1, D+1):
            y = Q(i, D)
            score += F(y, sum((1-y)**j/j for j in range(1, 41)))
        value = Q(score, D)
    else:
        low = 2*sum(a**j/j for j in range(1, 10, 2))
        value = 0
        i = 1
        while True:
            y = R**i
            top = F(y, i*low)
            if y < mesh[-1]:
                value += r**(i-1)*top
                break
            value += (1-r)*r**(i-1)*top
            i += 1
    return up(Q(3, 8)*value)


if __name__ == '__main__':
    rows = make_rows()
    result = []
    for i in range(100):
        val = certify(Q(i, 250), Q(i+1, 250), rows)
        result.append((val, i))
    worst = max(result)
    if worst != (3298505807, 78) or 100*worst[0] >= 33*S:
        raise ArithmeticError(worst)
    print(len(result), *worst)
