"""Finite certificate for the intermediate ratio range in WINDOWS.md."""
from fractions import Fraction as Q
from math import comb, factorial

S = 10**9
N = 100_000
PI = 3_141_592_653
DEG = 16
M = 8
D = 4**32
WEIGHTS = [comb(64, 32)] + [2*comb(64, 32+j) for j in range(1, 33)]


def table():
    # Approximate cos(pi*k/N) with error < 2/S, including reflection.
    common = (S*N)**2
    den = factorial(16)*common**8
    terms = [(-1)**j*(factorial(16)//factorial(2*j))*common**(8-j)
             for j in reversed(range(9))]
    first = []
    for k in range(N//2+1):
        y = (PI*k)**2
        value = 0
        for c in terms:
            value = value*y + c
        first.append(value*S//den)
    return first + [-z for z in reversed(first[:-1])]


def fold(k):
    return abs((k+N) % (2*N)-N)


def integral(cosine):
    # Lower bound on the integral of sin(pi*9*x/16)^64, 0<=x<=1.
    value = Q(WEIGHTS[0])
    for j in range(1, 33):
        v = cosine[fold((4-j)*N//8)]-2
        value += WEIGHTS[j]*Q(8*v, 9*j*(PI+(v >= 0)))
    return value/D


def factor(z, small, large):
    # Lower bound on S A(2x)/A(x) given cos(x) = z/S.
    p, d = small if S+2*z >= 0 else large
    return S + (S+2*z)*p*(S-z)//(d*S+p*(S-z))


def expectation(m, ranges, small, large, cosine):
    # First products. Lower bounds at odd indices, upper at even.
    bound = [S]*(DEG+1)
    ratio = [S]*(DEG//2+1)
    value = (WEIGHTS[0]+sum(WEIGHTS[DEG+1:]))*S
    for j in range(1, DEG+1):
        rem = 160_000*m*m
        if j % 2:
            bound[j] = S*(rem-j*j)//rem
        for lo, hi in ranges:
            a = (9*j*N*lo)//(8*m*S)
            b = -((-9*j*N*hi)//(8*m*S))
            left = 0 if b//(2*N)>a//(2*N) else min(fold(a), fold(b))
            right = (N if (b+N)//(2*N)>(a+N)//(2*N)
                     else max(fold(a), fold(b)))
            c = max(-S, cosine[right]-2)
            C = min(S, cosine[left]+2)
            if j % 2:
                p, d = large
                bound[j] = bound[j]*d*S//(d*S+p*(S-c))
                if 2*j <= DEG:
                    multiple = min(factor(c, small, large),
                                   factor(C, small, large))
                    ratio[j] = ratio[j]*multiple//S
            else:
                p, d = small
                bound[j] = -((-bound[j]*d*S)//(d*S+p*(S-C)))
        value += (-1)**j*WEIGHTS[j]*bound[j]
    # Use the paired products at j and 2j together.
    for j in range(1, DEG//2+1, 2):
        assert ratio[j] > 0
        excess = max(0, ratio[j]*bound[2*j]//S-bound[j])
        value -= min(excess*WEIGHTS[j], excess*WEIGHTS[2*j]*S//ratio[j])
    assert value > 0
    return Q(value, S*D)


def enclosure(a, b, delta, Delta, cosine, area):
    # q in [a/1000,b/1000], second parameter in [delta/100,Delta/100].
    q, Q1 = Q(a, 1000), Q(b, 1000)
    small = 2000*a, (1000-a)**2
    large = 2000*b, (1000-b)**2
    ranges = []
    lo, hi = S*delta//100, S
    while hi*800 > S:
        lo = lo*(1000-b)//(1000+b)
        hi = -((-hi*(1000-a))//(1000+a))
        ranges.append((lo, hi))
    subtotal = Q1**M/(1-Q1)
    for m in range(1, M+1):
        e = expectation(m, ranges, small, large, cosine)
        z = Q1**m
        rho = (1-q)/(1+q)/(1-z)*(1+m*(1-q)*z/(1-z))
        subtotal += Q1**(m-1)*min(1, rho)*e
    return (1-q*q)*Q(Delta, 100)*subtotal/(2*area)


if __name__ == "__main__":
    cosine = table()
    assert len(cosine) == N+1
    area = integral(cosine)
    assert area > Q("0.16658") and sum(WEIGHTS) == D
    for start, end, step, width in [
            (100,120,1,2), (120,150,2,3), (150,200,3,4),
            (200,250,5,5), (250,350,10,7), (350,500,10,7)]:
        values = [enclosure(i, min(i+step,end), k, min(k+width,100), cosine, area)
                  for i in range(start, end, step) for k in range(75,100,width)]
        worst = max(values)
        print(start, len(values), -(-worst*10**8 // 1), flush=True)
        assert worst < Q(1,4)
