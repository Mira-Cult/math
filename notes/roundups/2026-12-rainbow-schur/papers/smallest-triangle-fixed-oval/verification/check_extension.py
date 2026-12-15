"""Exact algebra controls for the fixed-oval paper. Python 3 + SymPy.
The smooth formal jet checks identities, NOT the analytic remainders.
Run from any working directory; no fixtures, no file writes.
"""
from math import factorial

from sympy import Poly, Rational as Q, expand, symbols

h, x, y, r = symbols("h x y r")
k, kp, kpp, kppp, m, v = symbols("k kp kpp kppp m v")
f, fp, fpp, g = symbols("f fp fpp g")


def check(expr):
    if expand(expr) != 0:
        raise AssertionError(expand(expr))


# Compute formal tangent coordinates independently by U'' = -k U.
# The k''' term drops out when taking the determinant through degree 5.
def tangent(a, b):
    jet = [a, b]
    for j in range(4):
        jet.append(-sum(c * jet[j-i] / factorial(i)
                        for i, c in enumerate((k, kp, kpp, kppp)[:j+1]))
                   / ((j+1)*(j+2)))
    return jet


u, w = tangent(1, 0), tangent(0, 1)
kernel = {(i, j): expand(u[i]*w[j] - w[i]*u[j])
          for i in range(6) for j in range(6-i)}
d = y-x
check(sum(x**i * y**j * p for (i, j), p in kernel.items())
      - d + k*d**3/6 + kp*(x+y)*d**3/12
      - k**2*d**5/120 + kpp*d**3*(3*x*x+4*x*y+3*y*y)/120)
area = {(i+1, j+1): (-1)**i * Q(1, (i+1)*(j+1)) * p
        for (i, j), p in kernel.items() if p != 0}
check(sum(p*h**(i+j) for (i, j), p in area.items())
      - h**3 + k*h**5/4 - (k**2/40-kpp/60)*h**7)
print("tangent determinant (degree 5), equal-gap double area (degree 7): OK")


def product(a, b):
    # h-series through relative degree 4
    return [expand(sum(a[i]*b[j-i] for i in range(j+1)))
            for j in range(5)]


def powers(u, sign):
    # physical gap / h; sign=1 left and -1 right
    p = [[1, 0, 0, 0, 0]]
    first = [u, 0, -u*f, sign*u*u*fp/2, u*(f*f-g)-u**3*fpp/6]
    for _ in range(6):
        p.append(product(first, p[-1]))
    # Independently compose the integrated density and proposed inverse.
    for j in range(5):
        t = first[j] - (u if j == 0 else 0)
        if j >= 2:
            t += f*p[1][j-2]
        if j >= 3:
            t -= sign*fp*p[2][j-3]/2
        if j == 4:
            t += fpp*p[3][0]/6 + g*p[1][0]
        check(t)
    return p


left, right = powers(1-r, 1), powers(1+r, -1)
terms = [0]*5
for (i, j), p in area.items():
    offset = i+j-3
    for l, t in enumerate(product(left[i], right[j])[:5-offset]):
        terms[l+offset] += p*t
terms = list(map(expand, terms))
for j, p in enumerate(terms):
    check(p.subs(r, -r) - (-1)**j*p)
check(terms[0]-(1-r*r))
check(terms[1])
check(terms[2].subs(r, 0) + 3*f + k/4)
D = 6*f*f - fpp/2 + 5*k*f/4 + k*k/40 - kpp/60
check(terms[4].subs(r, 0) - D + 3*g)
print("both inverse series, parity, balanced coefficients: OK")

subst = {f: (m-k)/12, fpp: -kpp/12}
check(terms[2].subs(r, 0).subs(subst) + m/4)
moments = {(0, 0): 1, (1, 0): m, (2, 0): m*m+v, (0, 1): 0}
avg = sum(c*moments[e] for e, c in Poly(D.subs(subst), k, kpp).terms())
check(avg - m*m/40 + 3*v/80)
print("mean and variance: OK")
