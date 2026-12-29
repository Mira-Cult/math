#!/usr/bin/env python3
"""Exact initial values of the affine one-extra-shift Busy Beaver function.

Companion to A Busy Beaver Function for Laver Equations, by Mira.
Requires Python 3.10+ and SymPy 1.14.0. Run:
    python -m pip install sympy==1.14.0
    python laver-equation-busy-beaver-replay.py

This calculation enumerates the length-minimizing variable relabelings
through 23 characters in the alphabet S,v,0,1,=. A word is a tuple with
-1 for S and nonnegative variable indices. The unbounded decision steps
are valid only for the occurrence patterns in this finite range; they
use the divisor and polynomial/residue arguments in the paper, not an
assumed numerical upper bound on all solutions. For positive words the
least bound is searched in the original unrestricted (r,d) domain.
All computations use exact integers and rational polynomials.
"""
import itertools as I, math as M, sympy as sp, collections
z = sp.Symbol('z')
poly_z = lambda x: sp.Poly(x, z, domain=sp.ZZ)

def root_cutoff(p):
    """Integer bound strictly beyond every positive root (Cauchy bound)."""
    if p.is_zero or p.degree() == 0:
        return 2
    c = list(map(int, p.all_coeffs()))
    return 2 + (sum(map(abs, c[1:])) + abs(c[0]) - 1) // abs(c[0])

def integer_polynomial_division(A, B):
    """Return D,Q,R with D*A = Q*B + R and degree(R)<degree(B)."""
    q, h = A.set_domain(sp.QQ).div(B.set_domain(sp.QQ))
    D = M.lcm(*[int(x.q) for x in q.all_coeffs() + h.all_coeffs()])
    return (D, poly_z(q.as_expr() * D), poly_z(h.as_expr() * D))

def intercept_coefficients(w, ds):
    """Return the affine intercept constant and all linear intercept coefficients."""
    p = 0
    c = [0] * len(ds)
    t = 1
    for v in w:
        if v < 0:
            p += t
        else:
            c[v] += t
            t *= ds[v]
    return (p, c)

def intercept_difference(A, B, ds):
    """Subtract the two coefficient lists; variable counts give equal slopes."""
    p, c = intercept_coefficients(A, ds)
    q, d = intercept_coefficients(B, ds)
    return (p - q, [a - b for a, b in zip(c, d)])

def bounded_solution(A, B, K, m):
    """Search all slopes and all but one relevant intercept; solve the last by division."""
    for ds in I.product(range(1, K + 1), repeat=m):
        if M.gcd(*(d - 1 for d in ds)) != 1:
            continue
        p, c = intercept_difference(A, B, ds)
        ids = [i for i in range(m) if c[i]]
        if not ids:
            if p == 0:
                return (ds, (0,) * m)
            continue
        j = ids.pop()
        for rs in I.product(range(K + 1), repeat=len(ids)):
            t = -p - sum((c[i] * r for i, r in zip(ids, rs)))
            if t % c[j] == 0 and 0 <= t // c[j] <= K:
                out = [0] * m
                out[j] = t // c[j]
                for i, r in zip(ids, rs):
                    out[i] = r
                return (ds, tuple(out))
    return None

def extended_gcd(a, b):
    """Bezout coefficients for nonnegative integers."""
    if not b:
        return (a, 1, 0)
    g, x, y = extended_gcd(b, a % b)
    return (g, y, x - a // b * y)

def constant_by_once_slope(w, x):
    """Write shift contribution as p(b)+a*q(b), where a occurs once."""
    a = b = 0
    c = [0, 0]
    for i in w:
        if i < 0:
            c[a] += z ** b
        elif i == x:
            a += 1
        else:
            b += 1
    return c

def solve_fixed_repeated_slope(c, A, B, b):
    """Solve the linear congruence and choose a coprime slope-minus-one pair."""
    c, a, p = (int(c.eval(b)), int(A.eval(b)), int(B.eval(b)))
    g = M.gcd(c, a)
    if p % g:
        return
    m = abs(c) // g
    a0 = 0 if m == 1 else -p // g * pow(a // g, -1, m) % m
    for t in range(b - 1):
        x = a0 + t * m
        if M.gcd(x - 1, b - 1) == 1:
            if x < 2:
                x += 2 * m * (b - 1)
            return (x, b)

def finite_divisibility_cutoff(p, q, h):
    """Beyond this cutoff a nonzero lower-degree remainder cannot be divisible by divisor."""
    return max(root_cutoff(p + h), root_cutoff(p - h), root_cutoff(h), root_cutoff(p), 2)

def one_occurrence_witness(A, B, cnt):
    """Exact unbounded decision for a balanced two-variable word with one once-occurring variable."""
    x = cnt.index(1)
    for ds in [(1, 2), (2, 1)]:
        p, c = intercept_difference(A, B, ds)
        if p == 0:
            return (ds, (0, 0))
        for i in range(2):
            if c[i] and -p % c[i] == 0 and (-p // c[i] >= 0):
                rs = [0, 0]
                rs[i] = -p // c[i]
                return (ds, tuple(rs))
    u, v = constant_by_once_slope(A, x)
    w, y = constant_by_once_slope(B, x)
    p0 = poly_z(u - w)
    p1 = poly_z(v - y)
    i = [k for k in A if k >= 0].index(x)
    j = [k for k in B if k >= 0].index(x)
    ans = None
    if i == j:

        def check(b):
            p, q = (int(p0.eval(b)), int(p1.eval(b)))
            if q == 0:
                return (2, b) if p == 0 else None
            if -p % q:
                return
            a = -p // q
            if a >= 2 and M.gcd(a - 1, b - 1) == 1:
                return (a, b)
        if p1.is_zero:
            if p0.is_zero:
                ans = (2, 2)
            else:
                lim = root_cutoff(p0)
        else:
            D, Q, H = integer_polynomial_division(p0, p1)
            if not H.is_zero:
                lim = finite_divisibility_cutoff(p1, p0, H)
            else:
                k = abs(int(Q.eval(1)) + D)
                assert k
                L = D * M.prod(sp.factorint(k))
                lim = max(root_cutoff(Q + 2 * D), root_cutoff(p1), 2) + L + 1
        if ans is None:
            for b in range(2, lim + 1):
                ans = check(b)
                if ans:
                    break
    else:
        ell = abs(i - j)
        c = poly_z((1 if i < j else -1) * z ** min(i, j) * sum((z ** k for k in range(ell))))
        if p1.is_zero:
            D, Q, H = integer_polynomial_division(p0, c)
            lim = finite_divisibility_cutoff(c, p0, H) if not H.is_zero else D + 2
        else:
            G = sp.gcd(c, p1).primitive()[1]
            C = c.exquo(G)
            A1 = p1.exquo(G)
            s, t, g = sp.gcdex(C.set_domain(sp.QQ), A1.set_domain(sp.QQ))
            assert g.degree() == 0
            s = sp.Poly(s.as_expr() / g.LC(), z, domain=sp.QQ)
            t = sp.Poly(t.as_expr() / g.LC(), z, domain=sp.QQ)
            R = M.lcm(*[int(x.q) for x in s.all_coeffs() + t.all_coeffs()])
            D, Q, H = integer_polynomial_division(p0, G)
            lim = finite_divisibility_cutoff(G, p0, H) if not H.is_zero else D * R * M.prod(sp.factorint(ell)) + 2
        for b in range(2, lim + 1):
            ans = solve_fixed_repeated_slope(c, p1, p0, b)
            if ans:
                break
    if not ans:
        return None
    a, b = ans
    ds = [b, b]
    ds[x] = a
    ds = tuple(ds)
    p, c = intercept_difference(A, B, ds)
    if p == 0:
        return (ds, (0, 0))
    g, u, v = extended_gcd(abs(c[0]), abs(c[1]))
    assert p % g == 0
    rs = [u * (-p // g) * (1 if c[0] >= 0 else -1), v * (-p // g) * (1 if c[1] >= 0 else -1)]
    for k in range(2):
        if rs[k] < 0:
            t = (-rs[k] + ds[k] - 2) // (ds[k] - 1)
            rs = [r + t * (d - 1) for r, d in zip(rs, ds)]
    assert p + sum((a * b for a, b in zip(c, rs))) == 0 and min(rs) >= 0, (A, B, ds, rs, c, p)
    return (ds, tuple(rs))

def two_repeated_witness(A, B):
    """Exact 90-case table, with arithmetic exclusion proof in the paper and explicit positive witnesses."""
    pairs = {'XXYY': {'XXYY': range(5), 'XYXY': [0], 'XYYX': [0, 1, 2, 3], 'YXXY': [0], 'YXYX': [0, 1, 2], 'YYXX': [0, 1, 2]}, 'XYXY': {'XXYY': [], 'XYXY': range(5), 'XYYX': [0], 'YXXY': [], 'YXYX': range(5), 'YYXX': [0, 1, 2, 3]}, 'XYYX': {'XXYY': [0, 1], 'XYXY': [0, 1], 'XYYX': range(5), 'YXXY': [], 'YXYX': [], 'YYXX': [0, 1, 2]}}
    ka = ''.join(('XY'[i] for i in A))
    kb = ''.join(('XY'[i] for i in B if i >= 0))
    pos = B.index(-1)
    bad = pos in pairs[ka][kb]
    for ds in [(1, 2), (2, 1)]:
        p, c = intercept_difference(A, B, ds)
        for i in range(2):
            if c[i] and -p % c[i] == 0 and (-p // c[i] >= 0):
                assert not bad
                rs = [0, 0]
                rs[i] = -p // c[i]
                return (ds, tuple(rs))
    if bad:
        return None
    for a in range(2, 101):
        for b in range(2, 101):
            if M.gcd(a - 1, b - 1) != 1:
                continue
            ds = (a, b)
            p, c = intercept_difference(A, B, ds)
            g = M.gcd(*c)
            if not g or p % g:
                continue
            gg, x, y = extended_gcd(abs(c[0]), abs(c[1]))
            assert gg == g
            rs = [x * (-p // g) * (1 if c[0] >= 0 else -1), y * (-p // g) * (1 if c[1] >= 0 else -1)]
            for k in range(2):
                if rs[k] < 0:
                    t = (-rs[k] + ds[k] - 2) // (ds[k] - 1)
                    rs = [r + t * (d - 1) for r, d in zip(rs, ds)]
            assert p + sum((x * y for x, y in zip(c, rs))) == 0 and min(rs) >= 0
            return (ds, tuple(rs))
    raise Exception(('missing positive', A, B))

def unbounded_witness(A, B, cnt):
    """Return an unrestricted witness or None using the exact finite-range classification."""
    m = len(cnt)
    if cnt == (2, 2):
        return two_repeated_witness(A, B)
    if m == 1:
        return ((2,), (0,)) if intercept_difference(A, B, (2,))[0] == 0 else None
    if m == 2:
        return one_occurrence_witness(A, B, cnt)
    assert m == 3 and cnt == (1, 1, 1)
    return bounded_solution(A, B, max(2, 4 * (A.count(-1) + B.count(-1))), m)

def weak_compositions(n, k):
    """Enumerate all allocations of shifts to a fixed number of gaps."""
    if k == 1:
        yield (n,)
        return
    for a in range(n + 1):
        for t in weak_compositions(n - a, k - 1):
            yield ((a,) + t)

def shift_insertions(w, l):
    """Insert shifts in all gaps of the given stripped word."""
    for g in weak_compositions(l, len(w) + 1):
        x = []
        for i, v in enumerate(w):
            x.extend([-1] * g[i])
            x.append(v)
        x.extend([-1] * g[-1])
        yield tuple(x)

def descending_partitions(n, k):
    """Enumerate positive count vectors in descending order."""
    if n == 0:
        yield ()
        return
    for i in range(min(n, k), 0, -1):
        for t in descending_partitions(n - i, i):
            yield ((i,) + t)

def canonical_left_strip(w, c):
    """For equal multiplicities, impose first-appearance ordering on the left."""
    for n in set(c):
        ids = [i for i, v in enumerate(c) if v == n]
        if sorted(ids, key=w.index) != ids:
            return False
    return True

def encode_word(w):
    """Return the literal five-symbol word (without the separator)."""
    return ''.join(('S' if i < 0 else 'v' + '1' * i + '0' for i in w))
hist = collections.defaultdict(lambda: [0, 0, 0, []])
maxub = 0
maxb = 0
hard = 0
for N in range(1, 6):
    for cnt in descending_partitions(N, N):
        base = 2 * sum(((i + 2) * c for i, c in enumerate(cnt))) + 2
        if base > 23:
            continue
        ps = sorted(set(I.permutations(tuple((i for i, c in enumerate(cnt) for _ in range(c))))))
        for l in range((23 - base) // 2 + 1):
            n = base + 2 * l
            h = hist[n]
            for p in ps:
                if not canonical_left_strip(p, cnt):
                    continue
                for q in ps:
                    for A in shift_insertions(p, l):
                        for B in shift_insertions(q, l + 1):
                            h[0] += 1
                            cap = None
                            for k in range(2, 5):
                                if bounded_solution(A, B, k, len(cnt)) is not None:
                                    cap = k
                                    break
                            if cap is None:
                                ans = unbounded_witness(A, B, cnt)
                                if ans is None:
                                    continue
                                ds, rs = ans
                                p0, c0 = intercept_difference(A, B, ds)
                                assert p0 + sum((c * r for c, r in zip(c0, rs))) == 0 and min(rs) >= 0
                                ub = max(*ds, *rs)
                                assert ub >= 5
                                maxub = max(maxub, ub)
                                hard += 1
                                lo, hi = (5, ub)
                                while lo < hi:
                                    mid = (lo + hi) // 2
                                    if bounded_solution(A, B, mid, len(cnt)):
                                        hi = mid
                                    else:
                                        lo = mid + 1
                                cap = lo
                                assert bounded_solution(A, B, cap, len(cnt))
                            h[1] += 1
                            if cap > h[2]:
                                h[2] = cap
                                h[3] = []
                            if cap == h[2]:
                                h[3].append(encode_word(A) + '=' + encode_word(B))
                            maxb = max(maxb, cap)
for n in sorted(hist):
    print(n, hist[n][:3], 'MAXEX', hist[n][3][:6], 'maxcount', len(hist[n][3]))
print('hard', hard, 'max_constructive_ub', maxub, 'max_least', maxb)

EXPECTED = {
    6: (2, 0, 0), 8: (6, 1, 2), 10: (15, 2, 2), 12: (44, 8, 2),
    14: (130, 32, 3), 16: (388, 115, 4), 18: (1236, 458, 7),
    20: (3969, 1726, 10), 22: (12595, 6116, 15),
}
assert {n: tuple(h[:3]) for n, h in hist.items()} == EXPECTED

# Exercise the entire special (2,2) table, including cases the fast
# bounded sweep in the enumeration would otherwise have bypassed.
special_counts = [0, 0, 0]
for A in [(0,0,1,1), (0,1,0,1), (0,1,1,0)]:
    for strip in set(I.permutations([0,0,1,1])):
        for B in shift_insertions(strip, 1):
            w = two_repeated_witness(A, B)
            special_counts[0] += 1
            if w is not None:
                special_counts[1] += 1
                cap = next(k for k in range(1, 6) if bounded_solution(A, B, k, 2))
                special_counts[2] = max(special_counts[2], cap)
            else:
                assert not bounded_solution(A, B, 5, 2)
assert special_counts == [90, 46, 5]
print("Two-repeated-variable table:", special_counts)
print("All exact normalized word counts and witness maxima verified.")

# Check the three-variable case with one slope 2 and explicit
# nonnegative intercept witnesses bounded by 6, as in the appendix.
for right in I.permutations(range(3)):
    count = 0
    for left_shifts in range(2):
        for left in shift_insertions((0, 1, 2), left_shifts):
            for candidate in shift_insertions(right, left_shifts + 1):
                solved = False
                for ds in [(2, 1, 1), (1, 2, 1), (1, 1, 2)]:
                    p0, coeffs = intercept_difference(left, candidate, ds)
                    if any(p0 + sum(c*r for c, r in zip(coeffs, rs)) == 0
                           for rs in I.product(range(7), repeat=3)):
                        solved = True
                        break
                count += solved
    assert count == (10 if right == (0, 1, 2) else 44)
print("Three-single-occurrence case checked for all six permutations.")
