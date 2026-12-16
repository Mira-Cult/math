#!/usr/bin/env python3
"""Exact finite checks for the 0333 coefficient compiler (standard library)."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial


def zero(n):
    return (Q(0),) * n


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def smul(k, a):
    return tuple(k*x for x in a)


def sub(a, b):
    return add(a, smul(-1, b))


def basis(n):
    return tuple(tuple(Q(i == j) for i in range(n)) for j in range(n))


def linear_combination(cs, vs, n):
    acc = zero(n)
    for c, v in zip(cs, vs):
        if c:
            acc = add(acc, smul(c, v))
    return acc


def lie(x, y):
    a, b, c = x
    p, q, r = y
    return 2*(c*p-a*r), 2*(b*r-c*q), a*q-b*p


def sl2mat(a):
    e, f, h = a
    return h, e, f, -h


def matmul(a, b):
    x, y, z, w = a
    p, q, r, s = b
    return x*p+y*r, x*q+y*s, z*p+w*r, z*q+w*s


class Lift:
    """Coordinates (E,F,H); m=(E,F) or all of sl2."""
    def __init__(self, h):
        self.h = h
        self.n = 3 if h is None else 2
        self.ij = list(combinations(range(self.n), 2))
        self.size = self.n + len(self.ij)
        self.b = basis(self.n)
        g = basis(3)
        self.even = tuple(lie(g[i], g[j]) for i, j in self.ij)
        self.beta = tuple(self.project(a) for a in self.even)
        self.triples = []
        for E in self.even:
            a = tuple(lie(E, v) for v in g[:self.n])
            assert all(x[self.n:] == zero(3-self.n) for x in a)
            self.triples.append(tuple(x[:self.n] for x in a))

    def project(self, x):
        if self.h is None:
            return x
        return sub(x, smul(x[2], self.h))[:2]

    def phi(self, a):
        return add(a[:self.n] + zero(3-self.n),
                   linear_combination(a[self.n:], self.even, 3))

    def wedge(self, x, y):
        return tuple(x[i]*y[j]-x[j]*y[i] for i, j in self.ij)

    def t(self, E, z):
        vals = [linear_combination(z, ts, self.n) for ts in self.triples]
        return linear_combination(E, vals, self.n)

    def d(self, E, F):
        vals = [add(self.wedge(self.t(E, self.b[i]), self.b[j]),
                    self.wedge(self.b[i], self.t(E, self.b[j])))
                for i, j in self.ij]
        return linear_combination(F, vals, len(self.ij))

    def bracket(self, a, b):
        v, E = a[:self.n], a[self.n:]
        w, F = b[:self.n], b[self.n:]
        return (sub(self.t(E, w), self.t(F, v))
                + add(self.wedge(v, w), smul(Q(1, 2), sub(self.d(E, F), self.d(F, E)))))

    def p(self, a):
        return (add(a[:self.n], linear_combination(a[self.n:], self.beta, self.n))
                + zero(len(self.ij)))

    def q(self, a):
        return sub(a, self.p(a))

    def check(self):
        b = basis(self.size)
        for x in b:
            assert self.phi(self.p(x))[:self.n] == self.project(self.phi(x))
            for y in b:
                assert self.phi(self.bracket(x, y)) == lie(self.phi(x), self.phi(y))
        return len(b)**2


def tensor_prod(a, b, n):
    out = defaultdict(Q)
    for w, x in a.items():
        for v, y in b.items():
            if len(w)+len(v) <= n:
                out[w+v] += x*y
    return {w: x for w, x in out.items() if x}


def bch_words(n):
    u = {(0,)*i + (1,)*j: Q(1, factorial(i)*factorial(j))
         for i in range(n+1) for j in range(n+1-i) if i+j}
    p, log = {(): Q(1)}, defaultdict(Q)
    for k in range(1, n+1):
        p = tensor_prod(p, u, n)
        for w, c in p.items():
            log[w] += Q((-1)**(k-1), k) * c
    ans = {}
    for j in range(1, n+1):
        assert sum(abs(c) for w, c in log.items() if len(w) == j) <= 8**j
    for w, c in log.items():
        if c:
            ans[w] = c / len(w)
    return ans


def convolution(U, V, op, dim):
    out = [zero(dim)] * len(U)
    for i, u in enumerate(U):
        if not any(u):
            continue
        for j, v in enumerate(V[:len(U)-i]):
            if any(v):
                out[i+j] = add(out[i+j], op(u, v))
    return out


def bch(lift, U, V, words):
    dim = lift.size
    out = [zero(dim)] * len(U)
    memo = {(0,): U, (1,): V}
    def word(w):
        if w not in memo:
            memo[w] = convolution(word(w[:-1]), memo[(w[-1],)], lift.bracket, dim)
        return memo[w]
    for w, c in words.items():
        if len(w) < len(U):
            out = [add(x, smul(c, y)) for x, y in zip(out, word(w))]
    return out


def mexp(U):
    out = [(Q(1), Q(0), Q(0), Q(1))] + [zero(4)] * (len(U)-1)
    p = out
    for k in range(1, len(U)):
        p = convolution(p, U, matmul, 4)
        out = [add(a, smul(Q(1, factorial(k)), b)) for a, b in zip(out, p)]
    return out


def series(lift, x, y, n, words):
    z = zero(lift.size)
    U = [z, x+zero(lift.size-lift.n)] + [z]*(n-1)
    V = [z, y+zero(lift.size-lift.n)] + [z]*(n-1)
    A = bch(lift, U, V, words)
    s = [z]*(n+1)
    for i in range(1, n+1):
        c = bch(lift, list(map(lift.p, s[:i+1])),
                list(map(lift.q, s[:i+1])), words)[i]
        s[i] = sub(A[i], c)
    a = [sl2mat(lift.phi(lift.p(z))) for z in s]
    b = [sl2mat(lift.phi(lift.q(z))) for z in s]
    X = [sl2mat(lift.phi(z)) for z in U]
    Y = [sl2mat(lift.phi(z)) for z in V]
    assert convolution(mexp(a), mexp(b), matmul, 4) == convolution(mexp(X), mexp(Y), matmul, 4)
    if lift.h == (0, 0, 1):
        sym = convolution(convolution(mexp(X), mexp([smul(2,v) for v in Y]), matmul, 4),
                          mexp(X), matmul, 4)
        assert sym == mexp([smul(2,v) for v in a])
    if lift.h is None:
        assert not any(any(v) for v in b)
    if lift.h == (1, 0, 1) and x == (1, 0) and y == (0, 1):
        assert lift.p(s[2])[:2] == (Q(-1, 2), Q(0))
        assert lift.p(s[3])[:2] == (Q(1, 12), Q(-2, 3))


def main():
    n = 7
    words = bch_words(n)
    ns, nb = 0, 0
    for h, data in (
            (None, [((1,2,3),(0,2,-4)), ((1,0,0),(0,1,0))]),
            ((0,0,1), [((1,0),(0,1)), ((1,3),(2,-2))]),
            ((1,0,1), [((1,0),(0,1)), ((3,2),(1,0))]),
            ((2,-3,1), [((1,0),(0,1)), ((1,1),(2,-1))])):
        L = Lift(h)
        nb += L.check()
        for x, y in data:
            series(L, x, y, n, words)
            ns += 1
    print(f"lift-transport basis pairs: {nb}")
    print(f"independent exact matrix-exponential identities: {ns} through degree {n}")
    print("group, symmetric/Bruck, and two nonsymmetric stabilizer choices")


if __name__ == "__main__":
    main()
