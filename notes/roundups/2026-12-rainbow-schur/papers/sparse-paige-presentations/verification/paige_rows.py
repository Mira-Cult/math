#!/usr/bin/env python3
"""Generate and replay the Paige presentation of proofs/short-translation-presentations.md.

Usage: python paige_rows.py [--emit] [q ...]. With no q, replay q=2,3,4,5.
The optional --emit runs only the compiler and writes unshared equations on
a,b,c to stdout. Default mode independently parses its output in the model.
"""
import argparse
from collections import deque
from hashlib import sha256
from math import gcd, isqrt


def prime_factors(n):
    out = []
    k = 2
    while k * k <= n:
        if n % k == 0:
            out.append(k)
            while n % k == 0:
                n //= k
        k += 1
    if n > 1:
        out.append(n)
    return out


def pow_by(mul, x, k):
    out = 1
    while k:
        if k & 1:
            out = mul(out, x)
        x = mul(x, x)
        k >>= 1
    return out


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def polyrem(a, b, p):
    a = trim(list(a))
    li = pow(b[-1], -1, p)
    while len(a) >= len(b):
        k = len(a) - len(b)
        c = a[-1] * li % p
        for i, bi in enumerate(b):
            a[k + i] = (a[k + i] - c * bi) % p
        trim(a)
    return a


class Field:
    def __init__(self, q):
        if q < 2:
            raise ValueError("q must be a prime power")
        p = next((r for r in range(2, isqrt(q) + 1) if q % r == 0), q)
        m, v = 0, q
        while v % p == 0:
            m, v = m + 1, v // p
        if v != 1:
            raise ValueError("q must be a prime power")
        self.p, self.m, self.q = p, m, q
        if m > 1:
            divs = prime_factors(m)
            for c in range(1, q):
                if c % p == 0:
                    continue
                f = self.digits(c) + [1]
                product = lambda x, y: self.polymul(x, y, f)
                if pow_by(product, p, q) != p:
                    continue
                for ell in divs:
                    t = self.digits(pow_by(product, p, p ** (m // ell)))
                    t[1] = (t[1] - 1) % p
                    a, b = f, trim(t)
                    while b:
                        a, b = b, polyrem(a, b, p)
                    if len(a) != 1:
                        break
                else:
                    self.modulus = f
                    break
            else:
                raise AssertionError("irreducible polynomial not found")
        if q <= 16:
            # The fixed cap is only for finite replay speed.
            neg = [self.neg(x) for x in range(q)]
            add = [[self.add(x, y) for y in range(q)] for x in range(q)]
            mul = [[self.mul(x, y) for y in range(q)] for x in range(q)]
            self.neg = lambda x: neg[x]
            self.add = lambda x, y: add[x][y]
            self.mul = lambda x, y: mul[x][y]

    def digits(self, x):
        out = []
        for _ in range(self.m):
            x, r = divmod(x, self.p)
            out.append(r)
        return out

    def enc(self, ds):
        x = 0
        for r in reversed(ds):
            x = x * self.p + r
        return x

    def neg(self, x):
        if self.m == 1:
            return -x % self.p
        return self.enc([(-r) % self.p for r in self.digits(x)])

    def add(self, x, y):
        if self.m == 1:
            return (x + y) % self.p
        return self.enc([(a + b) % self.p for a, b in zip(self.digits(x), self.digits(y))])

    def polymul(self, x, y, f):
        ds = [0] * (2 * self.m - 1)
        for i, ai in enumerate(self.digits(x)):
            for j, bj in enumerate(self.digits(y)):
                ds[i + j] += ai * bj
        for k in range(len(ds) - 1, self.m - 1, -1):
            c = ds[k] % self.p
            for j in range(self.m):
                ds[k - self.m + j] -= c * f[j]
        return self.enc([r % self.p for r in ds[:self.m]])

    def mul(self, x, y):
        if self.m == 1:
            return x * y % self.p
        return self.polymul(x, y, self.modulus)

    def primitive(self):
        divisors = prime_factors(self.q - 1)
        return next(x for x in range(1, self.q) if all(
            pow_by(self.mul, x, (self.q - 1) // f) != 1 for f in divisors))


zero = (0, 0, 0)
e1, e2, e3 = (1, 0, 0), (0, 1, 0), (0, 0, 1)
letters = "abc"


class Paige:
    def __init__(self, q, *, diagonal_at_three=False):
        self.F = F = Field(q)
        self.q = q
        self.one = self.canon((1, zero, zero, 1))
        self.card = q ** 3 * (q ** 4 - 1) // gcd(2, q - 1)
        if q in (2, 3) and not diagonal_at_three:
            seeds = (1, e1, zero, 1), (1, e2, zero, 1), (0, e3, self.vneg(e3), 1)
        else:
            u = F.primitive()
            seeds = ((0, e1, self.vneg(e1), u), (0, e2, self.vneg(e2), u),
                     (u, zero, zero, pow_by(F.mul, u, q - 2)))
        self.seeds = tuple(map(self.canon, seeds))
        self.invseeds = tuple(map(self.inv, self.seeds))

    def vneg(self, v):
        return tuple(map(self.F.neg, v))

    def canon(self, x):
        if self.F.p == 2:
            return x
        a, u, v, b = x
        return min(x, (self.F.neg(a), self.vneg(u), self.vneg(v), self.F.neg(b)))

    def inv(self, x):
        a, u, v, b = x
        return self.canon((b, self.vneg(u), self.vneg(v), a))

    def mul(self, x, y):
        a, u, v, b = x
        c, s, t, d = y
        A, M, N = self.F.add, self.F.mul, self.F.neg
        def dot(u, v):
            return A(A(M(u[0], v[0]), M(u[1], v[1])), M(u[2], v[2]))
        def cross(u, v, k):
            i, j = (k + 1) % 3, (k + 2) % 3
            return A(M(u[i], v[j]), N(M(u[j], v[i])))
        U = tuple(A(A(M(a, s[i]), M(d, u[i])), N(cross(v, t, i))) for i in range(3))
        V = tuple(A(A(M(c, v[i]), M(b, t[i])), cross(u, s, i)) for i in range(3))
        return self.canon((A(M(a, c), dot(u, t)), U, V, A(dot(v, s), M(b, d))))

    def translate(self, label, x):
        s = (self.seeds if label < 6 else self.invseeds)[label % 3]
        return self.mul(s, x) if label % 6 < 3 else self.mul(x, s)

    def tree(self):
        parent = {self.one: None}
        omit = set()
        todo = deque([self.one])
        while todo:
            x = todo.popleft()
            for label in range(12):
                y = self.translate(label, x)
                if y in parent:
                    continue
                parent[y] = (x, label)
                omit.add((label % 6, x if label < 6 else y))
                todo.append(y)
        assert len(omit) == len(parent) - 1
        return parent, omit


def extend(label, subterm):
    symbol = letters[label % 3]
    if label >= 6:
        symbol = "(" + symbol + "\\1)"
    if label % 6 < 3:
        return "(" + symbol + "*" + subterm + ")"
    return "(" + subterm + "*" + symbol + ")"


def normal_paths(L, parent):
    """ASCII fully-parenthesized ordinary terms, with no named subterms."""
    named = dict(zip(L.seeds, letters))
    named[L.one] = "1"
    terms, depth = {}, {}
    for x, edge in parent.items():
        if x in named:
            terms[x] = named[x]
        else:
            y, label = edge
            terms[x] = extend(label, terms[y])
        depth[x] = 0 if edge is None else 1 + depth[edge[0]]
    return terms, max(depth.values())


def equations(L, parent, omit, terms):
    for x in parent:
        for k in range(6):
            if (k, x) not in omit:
                y = L.translate(k, x)
                yield extend(k, terms[x]) + "=" + terms[y]


def eval_term(L, s):
    def parse(i):
        x = s[i]
        if x == "1":
            return L.one, i + 1
        if x in letters:
            return L.seeds[letters.index(x)], i + 1
        assert x == "("
        a, i = parse(i + 1)
        op = s[i]
        b, i = parse(i + 1)
        assert s[i] == ")"
        if op == "\\":
            a = L.inv(a)
        else:
            assert op == "*"
        return L.mul(a, b), i + 1
    x, i = parse(0)
    assert i == len(s)
    return x


def check_translations_q2(L, parent):
    """Exhaust the two translation identities on M*(2) using a small table."""
    points = list(parent)
    to_id = {x: i for i, x in enumerate(points)}
    table = [[to_id[L.mul(x, y)] for y in points] for x in points]
    inv = [to_id[L.inv(x)] for x in points]
    n = len(points)
    for x in range(n):
        X, ix = table[x], inv[x]
        for y in range(n):
            Y = table[y]
            XY = table[X[y]]
            YX = Y[x]
            for z in range(n):
                assert XY[z] == table[X[Y[table[z][ix]]]][x]
                assert table[z][YX] == X[table[table[table[ix][z]][y]][x]]
    return n ** 3


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("orders", nargs="*", type=int)
    p.add_argument("--emit", action="store_true")
    args = p.parse_args()
    for q in args.orders or [2, 3, 4, 5]:
        L = Paige(q)
        parent, omit = L.tree()
        assert len(parent) == L.card
        terms, depth = normal_paths(L, parent)
        if args.emit:
            print(f"# q={q} |M*(q)|={L.card} generators: a b c")
            for equation in equations(L, parent, omit, terms):
                print(equation)
            continue
        for x, term in terms.items():
            assert eval_term(L, term) == x
        for k, x in omit:
            target = L.translate(k, x)
            # Omitted positive slot equals either a chosen forward tree edge,
            # or the reverse of its chosen inverse tree edge.
            assert parent[target] == (x, k) or parent[x] == (target, k + 6)
            assert L.translate(k + 6, target) == x
        count, h = 0, sha256()
        for eq in equations(L, parent, omit, terms):
            left, right = eq.split("=")
            assert eval_term(L, left) == eval_term(L, right)
            h.update((eq + "\n").encode("ascii"))
            count += 1
        assert count == 5 * L.card + 1
        print(f"q={q} states={L.card} root_depth={depth} omitted={len(omit)} "
              f"retained={count} sha256={h.hexdigest()}", flush=True)
        if q == 2:
            print(f"q=2 translation triples={check_translations_q2(L, parent)}", flush=True)
        if q == 3:
            bad = Paige(3, diagonal_at_three=True)
            assert bad.seeds[2] == bad.one
            badsize = len(bad.tree()[0])
            assert badsize < L.card
            print(f"q=3 literal diagonal recipe reaches only {badsize} states", flush=True)


if __name__ == "__main__":
    main()
