#!/usr/bin/env python3
"""Deterministic finite controls for the local proof, not a model checker for FO(Q)."""

from fractions import Fraction
from itertools import combinations, product
from math import ceil, floor, lcm, comb, factorial
from random import Random


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def sign(x):
    return (x > 0) - (x < 0)


def pow2(k):
    return k > 0 and k & (k-1) == 0


# An affine form: parameter normal, fiber coefficient, intercept, signed dyadics.
def roots(forms, v, R):
    values = []
    for a, b, c, powers in forms:
        if b:
            z = dot(a, v) + c + sum(p for p in powers if abs(p) >= R)
            values.append(Fraction(-z, b))
    return values


def signs(forms, v, t, R, coarse):
    return tuple(sign(dot(a, v) + b*t + c +
                      sum(p for p in powers if not coarse or not b or abs(p) >= R))
                 for a, b, c, powers in forms)


def evaluator(forms, v, t, R, coarse, n, M, style, weights):
    if not 0 <= t < n:
        return False
    s = signs(forms, v, t, R, coarse)
    # Forms 2 and 3 cut out an easily controlled interval; 4–on include
    # coincident, rational, and endpoint-near roots and parameter-only tests.
    if style == 0:
        return s[2] >= 0 and s[3] <= 0
    if style == 1:
        return s[2] >= 0 and s[3] <= 0 and (t-v[0]) % M == 0
    if style == 2:
        return (s[4] == 0 or s[5] >= 0) and s[-1] >= 0
    return (dot(tuple(x+1 for x in s), weights) + t % M +
            v[0] % M + 3*(v[1] % M)) % 7 < 3


def coarse_from_roots(n, forms, v, R, M, style, weights):
    cuts = sorted(set(roots(forms, v, R)))
    total = 0
    for p in cuts:
        if p.denominator == 1:
            total += evaluator(forms, v, int(p), R, True, n, M, style, weights)
    for left, right in zip(cuts, cuts[1:]):
        for b in range(M):
            lo = floor((left-b)/M)+1
            hi = ceil((right-b)/M)-1
            if lo <= hi:
                assert evaluator(forms, v, b+M*lo, R, True, n, M, style, weights) == \
                       evaluator(forms, v, b+M*hi, R, True, n, M, style, weights)
                if evaluator(forms, v, b+M*lo, R, True, n, M, style, weights):
                    total += hi-lo+1
    return total


def test_clusters():
    rng = Random(261733)
    moves = gates = power_hits = vetoes = touching = rigid_pairs = 0
    for k in range(460):
        n = rng.randrange(360, 680)
        R = 4 if k % 4 == 2 else rng.randrange(4, 11)
        M = rng.randrange(1, 4)
        x = rng.randrange(0, 5) if k % 4 == 0 else rng.randrange(n//5, n//4)
        if k % 4 == 1:
            y = n-rng.randrange(2, 6)
        elif k % 4 == 2:
            y = x+255
        else:
            y = rng.randrange(3*n//4, 4*n//5)
        v = (x, y)
        step = M * rng.choice((-2, -1, 1, 2))
        dx = 0 if k % 4 == 0 else step
        dy = 0 if k % 4 in (1, 2) else rng.choice((-step, 0, step))
        if (dx, dy) == (0, 0):
            dx = step
        w = (x+dx, y+dy)
        if not all(0 <= z < n for z in w) or max(abs(dx), abs(dy)) > R:
            continue
        forms = [((0, 0), 1, 0, ()), ((0, 0), 1, 1-n, ()),
                 ((-1, 0), 1, 0, ()), ((0, -1), 1, 0, ()),
                 ((-2, 0), 2, 1, (-2, 1)), ((0, -3), 3, 0, (1, 2)),
                 ((-1, 0), 1, 64, (-64, 2)), ((0, 2), -2, 0, (-1,)),
                 ((1, -1), 0, n//2, (-2, 1)), ((0, 1), 0, -y, (1,))]
        # One randomly signed small offset; a slope shares a cluster anchor.
        for _ in range(3):
            q = rng.choice((-3, -2, -1, 1, 2, 3))
            a = (-q, 0) if rng.randrange(2) else (0, -q)
            forms.append((a, q, rng.randrange(-3, 4), (rng.choice((-2, -1, 1, 2)),)))
        if any(sign(dot(a,v)+c+sum(ps)) != sign(dot(a,w)+c+sum(ps))
               for a,b,c,ps in forms if not b):
            continue
        rv, rw = roots(forms, v, R), roots(forms, w, R)
        ordered = sorted(range(len(rv)), key=rv.__getitem__)
        clusters = [[ordered[0]]]
        for j in ordered[1:]:
            if rv[j] - rv[clusters[-1][-1]] <= 20*R:
                clusters[-1].append(j)
            else:
                clusters.append([j])
        if any(len({rw[j]-rv[j] for j in group}) != 1 for group in clusters):
            continue
        moves += 1
        if any(0 in group and len(group) > 1 or 1 in group and len(group) > 1
               for group in clusters):
            touching += 1
        for first, second in zip(clusters, clusters[1:]):
            assert min(rw[j] for j in second) - max(rw[j] for j in first) > 8*R
            rigid_pairs += 1
        for group in clusters:
            assert all((rw[j]-rv[j]).denominator == 1 and int(rw[j]-rv[j]) % M == 0
                       for j in group)
        weights = tuple(rng.randrange(1, 19) for _ in forms)
        for style in range(4):
            values = []
            for vv in (v, w):
                fine = sum(evaluator(forms, vv, t, R, False, n, M, style, weights)
                           for t in range(n))
                coarse = sum(evaluator(forms, vv, t, R, True, n, M, style, weights)
                             for t in range(n))
                assert coarse == coarse_from_roots(n, forms, vv, R, M, style, weights)
                values.append((fine, coarse))
            (f0, c0), (f1, c1) = values
            assert f0-c0 == f1-c1
            if c0 == c1:
                assert pow2(f0) == pow2(f1)
            if pow2(f0) or pow2(f1):
                power_hits += 1
                # The veto form is precisely the coarse comparison which
                # must be frozen by §2.3 when a true power hit changes.
                power = f0 if pow2(f0) else f1
                assert abs(c0-power) <= 30*len(rv)*(R+1)
            if pow2(f0) != pow2(f1):
                vetoes += 1
                assert c0 != c1
            gates += 1
    assert moves > 30 and touching > 20 and power_hits > 20 and vetoes > 20
    print(f"clusters: {moves} nonzero transports, {touching} sentinel-cluster fixtures, "
          f"{rigid_pairs} neighboring cluster gaps, {gates} fine/coarse count pairs, "
          f"{power_hits} true power endpoints, {vetoes} changing power hits needing veto")


def test_projection():
    rng = Random(731733)
    transports = two = adjusted = endpoint = 0
    M, B, r = 2, 4, 2
    Mp = M*lcm(*range(1, B+1))
    rho, W = 4*r*B*Mp, 4*r*B*Mp
    rho_prime = rho/(r*B)
    Wp = 2*B*W + 2*r*B**2*rho_prime + W
    n = 200000
    for k in range(3000):
        x = tuple(rng.randrange(n//6, 5*n//6) for _ in range(r))
        t = rng.randrange(W//2) if k % 3 == 0 else rng.randrange(n//4, 3*n//4)
        d = (Mp, Mp*rng.choice((-1, 1)))
        xp = tuple(y+v for y,v in zip(x,d))
        # Plant compatible active forms; insert a partially random competing form.
        shift = 0 if t < W else Mp*rng.choice((-1, 0, 1))
        forms = [((0,0), 1, 0), ((0,0), 1, -(n-1))]
        for i in range(4):
            b = rng.choice((-2,-1,1,2))
            a1 = rng.randrange(-B, B+1)
            a0 = -b*shift//Mp - a1*(d[1]//Mp)
            if abs(a0) > B:
                continue
            a = (a0, a1)
            forms.append((a, b, -dot(a,x)-b*t + rng.randrange(-W//2,W//2)))
        if k % 5 == 0:
            a = (1,1)
            forms.append((a, 0, -dot(a,x) + rng.choice((0,2*W))))
        def go(v, u, T, anchor):
            D = tuple(uj-vj for uj,vj in zip(u,v))
            if max(abs(z) for z in D) > rho_prime:
                return None
            for a,b,c in forms:
                if not b and abs(dot(a,anchor)+c) <= Wp and dot(a,D):
                    return None
            for (a,b,c),(aa,bb,cc) in combinations(forms,2):
                if b and bb:
                    s = tuple(bb*z-b*zz for z,zz in zip(a,aa))
                    if abs(dot(s,anchor)+bb*c-b*cc) <= Wp and dot(s,D):
                        return None
            active = [(a,b,c) for a,b,c in forms if abs(dot(a,v)+b*T+c) <= W]
            nonzero = [(a,b) for a,b,_ in active if b]
            Dt = Fraction(-dot(nonzero[0][0],D),nonzero[0][1]) if nonzero else 0
            assert (not isinstance(Dt,Fraction) or Dt.denominator==1) and int(Dt)%M==0
            assert abs(Dt)<=rho
            assert all(dot(a,D)+b*Dt==0 for a,b,_ in active)
            assert 0 <= T+Dt < n
            return int(T+Dt), bool(Dt), len(nonzero)
        out = go(x,xp,t,x)
        if out:
            assert go(xp,x,out[0],x) is not None
            transports += 1
            adjusted += out[1]
            two += out[2] >= 2
            endpoint += t < W
    assert transports > 1000 and adjusted > 200 and two > 100 and endpoint > 100
    print(f"projection: {transports} forward/backward transports, {adjusted} moved witnesses, "
          f"{two} multiply-constrained witnesses, {endpoint} active endpoints")
    endpoints = 0
    for q,M,c,b in product(range(1,13),range(1,10),range(-35,37),range(0,3)):
        b %= M
        s = (q*b-c) % (q*M)
        low = (c+s)//q
        assert low == b+M*ceil(Fraction(c-q*b,q*M))
        s = (c-q*b) % (q*M)
        high = (c-s)//q
        assert high == b+M*floor(Fraction(c-q*b,q*M))
        endpoints += 2
    print(f"affine rounding: {endpoints} exact signed endpoint checks")


def test_sparse_and_crt():
    intervals = 0
    for n,d in product((11, 15, 16, 17, 31, 32, 33, 50, 65, 90, 130), range(2,5)):
        for x in range(1,n):
            p = 1 << (x-1).bit_length()
            weights = [1 << i for i in range(n.bit_length()) if p <= 1 << i < n]
            starts = sorted({sum(c) for j in range(d+1) for c in combinations(weights,j)})
            used = set()
            for y,s in enumerate(starts,1):
                if s+x >= n:
                    break
                interval = set(range(s,s+x))
                assert not (used & interval)
                used |= interval
                assert len(used) == x*y
                intervals += 1
    quantitative = 0
    for h,d in product((128,256,1024,4096),range(2,7)):
        n = (1<<h)+1
        m = 2*h+4
        t = d
        while (t-d+1)**d < factorial(d)*m:
            t += 1
        cap = (n-1) >> (t+1)
        assert m*m <= cap and comb(t,d)>=m
        p = 1<<(cap-1).bit_length()
        assert p<<t <= n-1
        quantitative += 1
    crts = 0
    for n in range(2,23):
        m = 2*(n+1).bit_length()+2
        for a,b,c in product(range(n),repeat=3):
            exists_reject = any((a*b-c) % j for j in range(2,m+1))
            assert exists_reject == (a*b != c)
            crts += 1
    print(f"sparse/CRT: {intervals} literal disjoint prefixes, {quantitative} large range "
          f"envelopes, {crts} exact finite CRT triples")


if __name__ == "__main__":
    test_clusters()
    test_projection()
    test_sparse_and_crt()

