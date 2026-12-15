"""Independent enumeration of centrally nilpotent loops of order 24.
Uses flag cancellation in both the quotient and the loop.
No external inputs. Run with python3 code/count_order24.py from this problem directory.
"""
from functools import cache
from itertools import permutations, product


def div(x, y):
    q, rem = divmod(x, y)
    assert rem == 0
    return q


def cyclic(n):
    return tuple(tuple((x + y) % n for y in range(n)) for x in range(n))


def elementary(d):
    return tuple(tuple(x ^ y for y in range(2**d)) for x in range(2**d))


def cross(J, B):
    n = len(B)
    return tuple(tuple(z*n + c for z in r for c in s) for r in J for s in B)


def perms(n):
    return ((0,) + u for u in permutations(range(1, n)))


@cache
def aut(X):
    assert len(X) <= 8
    return tuple(a for a in perms(len(X))
                 if all(a[z] == X[a[x]][a[y]] for x, u in enumerate(X)
                        for y, z in enumerate(u)))


def extension(J, B, t):
    n = len(B)
    return tuple(tuple(z*n + B[c][t[x,y]] for y, z in enumerate(r)
                       for c in s) for x, r in enumerate(J) for s in B)


@cache
def bases(n):
    if n <= 3:
        return cyclic(n),
    if n == 4:
        return cyclic(4), elementary(2)
    assert n == 6
    # Nilpotence gives a central C2 or C3. The second case gives C6.
    # All therefore occur over C3 with kernel C2. Deduplicate by relabelling.
    reps = []
    for bits in product(range(2), repeat=4):
        t = dict.fromkeys(product(range(3), repeat=2), 0)
        t.update(zip(product((1,2), repeat=2), bits))
        X = extension(cyclic(3), cyclic(2), t)
        if not any(all(a[z] == Y[a[x]][a[y]] for x, u in enumerate(X)
                       for y, z in enumerate(u)) for Y in reps for a in perms(6)):
            reps.append(X)
    assert len(reps) == 3
    return tuple(reps)


def flags(d):
    # Dimensions of a nonempty flag ending in dimension d.
    for mask in range(1 << (d - 1)):
        D = tuple(i for i in range(1,d) if (mask >> (i-1)) & 1) + (d,)
        yield D, tuple(b for b in aut(elementary(d))
                       if all(max(b[:2**i]) < 2**i for i in D))


def marked_quotients(n):
    # Yield all characteristic-prime inclusion-exclusion terms.
    for odd in range(1 + (n % 3 == 0)):
        for d in range(0 if odd else 1, n.bit_length()):
            j, r = divmod(n, 2**d * 3**odd)
            if r:
                continue
            for D, betas in flags(d) if d else [((), ((0,),))]:
                B = elementary(d)
                if odd:
                    B = cross(cyclic(3), B)
                    betas = tuple(tuple((v*i % 3)*2**d + x
                                        for i in range(3) for x in b)
                                  for b in betas for v in (1, 2))
                for i, J in enumerate(bases(j)):
                    yield (D, odd, i), (-1)**(len(D) + odd - 1), J, B, betas


def cycles(a):
    seen = set()
    for x, y in product(range(1, len(a)), repeat=2):
        if (x,y) in seen:
            continue
        cycle = []
        while (x,y) not in seen:
            seen.add((x,y))
            cycle.append((x,y))
            x, y = a[x], a[y]
        yield tuple(cycle)


def fixed_tables(J, B, alpha_pairs, beta, tau):
    """Solve theta(ax,ay) = b theta(x,y) + delta tau(x,y) cyclewise."""
    neg = tuple(row.index(0) for row in B)
    choices = []
    for c in alpha_pairs:
        ds = [B[tau[J[x][y]]][neg[B[tau[x]][tau[y]]]] for x,y in c]
        variants = []
        for start in range(len(B)):
            u = start
            values = []
            for z in ds:
                values.append(u)
                u = B[beta[u]][z]
            if u == start:
                variants.append(tuple(zip(c, values)))
        if not variants:
            return
        choices.append(variants)
    t = dict.fromkeys(product(range(len(J)), repeat=2), 0)
    for patches in product(*choices):
        for patch in patches:
            t.update(patch)
        yield extension(J, B, t)


def rank2(rows):
    piv = {}
    for v in rows:
        while v:
            i = v.bit_length()
            if i not in piv:
                piv[i] = v
                break
            v ^= piv[i]
    return len(piv)


def top2(F, pairs):
    """Orbit-summed coboundary rank over F2."""
    bits = [0] + [1 << i for i in range(11)]
    rows = []
    for c in pairs:
        row = 0
        for x,y in c:
            row ^= bits[x] ^ bits[y] ^ bits[F[x][y]]
        rows.append(row)
    return 1 << (len(rows) - rank2(rows))


def rank3(rows):
    piv = {}
    for v in rows:
        for i in range(len(v)):
            s = v[i]
            if not s:
                continue
            if i not in piv:
                piv[i] = [s*x % 3 for x in v]
                break
            v = [(x - s*y) % 3 for x,y in zip(v, piv[i])]
    return len(piv)


def top3(F, pairs):
    total = 0
    for b in (1, -1):
        rows = []
        for c in pairs:
            if b**len(c) != 1:
                continue
            row = [0]*len(F)
            for i, (x,y) in enumerate(c):
                v = b**i
                row[x] -= v
                row[y] -= v
                row[F[x][y]] += v
            rows.append([x % 3 for x in row[1:]])
        total += 3 ** (len(rows) - rank3(rows))
    return total


def double_count(J, B, betas, p):
    """Count orbits on two successive extensions with marked flags."""
    j, b = len(J), len(B)
    base, total = 0, 0
    taus = [(0,) + t for t in product(range(b), repeat=j-1)]
    for a in aut(J):
        if j == 6:
            # b=2. For identity a, only homomorphism translations contribute.
            h = sum(all(t[J[x][y]] == (t[x] ^ t[y])
                        for x,y in product(range(6), repeat=2)) for t in taus)
            assert b == 2 and len(betas) == 1 and h in (1,2)
            if a == tuple(range(j)):
                base += h * 2**25
                total += 2**110 * h * (2**25 + 32//h)
                total += (h-1) * 2**66 * (2**25 + 2**23)
            else:
                fixed = [i for i in range(1,6) if a[i] == i]
                assert len(fixed) == 1 and all(a[a[i]] == i for i in range(6))
                assert J[fixed[0]][fixed[0]] == 0
                assert all(t[fixed[0]] or not any(t) for t in taus
                           if all(t[J[x][y]] == (t[x] ^ t[y])
                                  for x,y in product(range(6), repeat=2)))
                base += 2**16
                total += 2**15 * (3 * 2**58 + h * 2**56)
            continue
        alpha_pairs = tuple(cycles(a))
        for beta, tau in product(betas, taus):
            g = tuple(a[x]*b + B[beta[i]][tau[x]] for x in range(j) for i in range(b))
            pairs = tuple(cycles(g))
            for F in fixed_tables(J, B, alpha_pairs, beta, tau):
                base += 1
                total += top2(F, pairs) if p == 2 else top3(F, pairs)
    normalizer = len(aut(J)) * len(betas) * len(taus)
    return div(base, normalizer), div(total, normalizer * (p-1))


def main_term(p):
    n = 24//p
    base, total = 0, 0
    for key, sign, J, B, betas in marked_quotients(n):
        b, t = double_count(J, B, betas, p)
        print('quotient', n, key, sign, b, t, flush=True)
        base += sign*b
        total += sign*t
    print('n=', n, 'classes', base, 'marked', total, flush=True)
    return total


def coker(rows, q, p):
    """Order of the cokernel of matrix rows modulo q, a power of p."""
    rows = [[x % q for x in row] for row in rows]
    n, m = len(rows), len(rows[0])
    result = 1
    for i in range(n):
        step, pivot = q, None
        for j in range(i, n):
            for k in range(i, m):
                u = rows[j][k]
                if not u:
                    continue
                d = 1
                while u % p == 0:
                    u //= p
                    d *= p
                if d < step:
                    step, pivot = d, (j,k)
                if step == 1:
                    break
            if step == 1:
                break
        if pivot is None:
            return result * q**(n-i)
        result *= step
        j, k = pivot
        rows[i], rows[j] = rows[j], rows[i]
        for row in rows[i:]:
            row[k], row[i] = row[i], row[k]
        inv = pow(rows[i][i]//step, -1, q)
        w = [x*inv % q for x in rows[i]]
        for j in range(i+1, n):
            r = rows[j][i]//step
            if r:
                rows[j] = [(x-r*y) % q for x,y in zip(rows[j],w)]
        # Clearing row i by column operations leaves the lower block unchanged.
    return result


def fixed_extension(J, alpha, p, orders, beta):
    """Count fixed classes modulo coboundaries via a single cokernel."""
    scales = []
    size = 1
    for r in orders:
        scales.append(size)
        size *= r
    assert size == len(beta)
    d = len(orders)
    m = len(J)-1
    num = m*m*d
    rows = []
    for x, y in product(range(1, m+1), repeat=2):
        for i, r in enumerate(orders):
            row = [0]*(2*num + m*d)
            for k in range(d):
                row[((x-1)*m+y-1)*d+k] = (beta[scales[k]]//scales[i]) % r
            row[((alpha[x]-1)*m+alpha[y]-1)*d+i] -= 1
            if J[x][y]:
                row[num + (J[x][y]-1)*d+i] += 1
            row[num + (x-1)*d+i] -= 1
            row[num + (y-1)*d+i] -= 1
            row[num + m*d + len(rows)] = r
            rows.append(row)
    return coker(rows, max(orders), p) if rows else 1


def mark(orders, betas, odd):
    j = 24 // (len(betas[0]) * 3**odd)
    total = 0
    for J in bases(j):
        subtotal = 0
        for a in aut(J):
            fixed = sum(fixed_extension(J, a, 2, orders, b) for b in betas)
            if odd:
                fixed *= sum(fixed_extension(J, a, 3, (3,), b) for b in aut(cyclic(3)))
            subtotal += fixed
        total += div(subtotal, len(aut(J))*len(betas)*2**odd)
    return total


def combine(M1, M3):
    counts = {}
    for odd in (0,1):
        for d in (1,2,3):
            for D, betas in flags(d):
                v = M1 if not odd and D == (1,) else mark((2,)*d, betas, odd)
                print('M', D, 'odd', odd, v, flush=True)
                k = (D[0], odd)
                counts[k] = counts.get(k, 0) + (-1)**(len(D)-1)*v
    print('ranks indexed by 2-rank and whether C3 required', counts)
    G42 = cross(cyclic(2), cyclic(4))
    bs = tuple(b for b in aut(G42) if max(b[:4]) < 4)
    at_least4 = []
    at_least8 = []
    for odd in (0,1):
        u = mark((4,), aut(cyclic(4)), odd)
        v = mark((4,2), bs, odd)
        w = mark((8,), aut(cyclic(8)), odd)
        print('M_C4, M_{C4<C4xC2}, M_C8, odd', odd, u, v, w)
        at_least4.append(u-v)
        at_least8.append(w)
    even_only = [counts[d,0] - counts[d,1] for d in (1,2,3)]
    total = sum(even_only) + M3
    c8 = at_least8[0] - at_least8[1]
    c4 = at_least4[0] - at_least4[1] - c8
    c2 = even_only[0] - c4 - c8
    c6 = counts[1,1] - at_least4[1]
    print('centres exactly C2, C4, C6, C8:', c2, c4, c6, c8)
    print('Table 2 terms combined', M3 + sum(even_only[1:]))
    print('centre at least 3', total-c2)
    print('total', total)


if __name__ == '__main__':
    combine(main_term(2), main_term(3))
