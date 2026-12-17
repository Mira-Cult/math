"""Two-column insertions in Section 6.2. Python 3.11+, no dependencies.

The output is k times the desired matrix ENTRYWISE. Input S and D are
unscaled. signed_count takes an already reduced matrix with known factor
(-2)^r and a >= 2, not a Boolean formula. The k=2 case uses compile.js.
"""
from itertools import product
from math import prod


def cycle(S, D, k, t):
    """Return kZ for the two-column insertion lemma."""
    n = len(D)
    assert n >= 3 and t >= 0 and k >= 2
    assert len(S) == n - 1
    assert all(len(row) == n-1 and set(row) <= {-1, 0, 1} for row in S)
    assert all(len(row) == n and set(row) <= {-1, 1} for row in D)
    signs = (1, -1)
    cols = [(j, u, v) for j in range(n) for u, v in product(signs, repeat=2)]
    cols += [(j, w, w) for j in range(n, n+t) for w in signs]

    def row(f):
        # On short blocks u = v = w, and the column correction is w.
        return [f(j, u, v) * (u if j >= n else 1) for j, u, v in cols]

    links = [(i, (i-1) % (n+t)) for i in range(n+t)]
    b = sum(max(i, j) >= n for i, j in links)
    Z = [row(lambda j, u, v: (-1)**(n+t+b)*k*(u*v if j == 0 else u))]
    for s in S:
        Z.append(row(lambda j, u, v: k*(s[j-1]*u*v if 0 < j < n and s[j-1] else 1)))
    for i, prev in links:
        for eta in signs:
            def entry(j, u, v):
                if j == i or j == prev:
                    return eta*(u if j == i else v)*(k if j < n else 1)
                return k
            flip = -1 if eta == -1 and max(i, prev) >= n else 1
            Z.append([flip*x for x in row(entry)])
    for d in D:
        Z.append(row(lambda j, u, v: k*(d[j] if j < n else 1)))
    assert len(Z) == 4*n+2*t
    assert all(len(r) == len(Z) and set(r) <= {-k, 1, k} for r in Z)
    return Z


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def signed_count(A, r, a):
    """Return 2^a Z with per(Z) = per(A)/(-2)^r. Unary cost in r."""
    h, q, k = len(A), 2*a-2, 1 << a
    assert a >= 2 and r >= 0 and h >= 1
    assert all(len(row) == h and set(row) <= {-1, 0, 1} for row in A)
    D = [[(-1)**((i & j).bit_count()) for j in range(4)] for i in range(4)]
    while len(D) < h+2*q+2:
        D = [[x//k for x in row] for row in cycle(identity(len(D)-1), D, k, 0)]
    n = len(D)
    e = 4*n+(4*n-7)//3+r
    t = (e+q-1)//q
    s = q*t-e
    assert 0 <= s < q and h+1+2*s <= n-1
    S = identity(n-1)
    for i, row in enumerate(A):
        S[i][:h] = row
    S[h][h] = (-1)**r
    for i in range(h+1, h+1+2*s, 2):
        S[i][i+1] = S[i+1][i] = 1
    return cycle(S, D, k, t)


def permanent(M):
    """Ryser's formula, for small controls only."""
    n = len(M)
    sums = [0]*n
    total = 0
    for step in range(1, 1 << n):
        j = (step & -step).bit_length()-1
        direction = 1 if (step ^ (step >> 1)) & (1 << j) else -1
        for i, row in enumerate(M):
            sums[i] += direction*row[j]
        total += (-1)**(n+step)*prod(sums)
    return total


if __name__ == "__main__":
    D = [[1, 1, 1], [1, -1, 1], [1, 1, -1]]
    assert permanent(D) != 0
    cases = 0
    for t, k in [(0, 4), (1, 4), (2, 4), (3, 4), (1, 8), (2, 16), (1, 32), (2, 6)]:
        for S in (identity(2), [[-1, 0], [1, 1]], [[1, 1], [1, -1]]):
            Z = cycle(S, D, k, t)
            assert permanent(Z) == k**(len(Z)-2*t) * 2**12 * 4**t * permanent(S)*permanent(D)
            cases += 1
    print(cases, "exact comparisons")
    for a in (2, 3, 4, 5, 6, 12):
        for r in (0, 1):
            A = [[1]] if r == 0 else [[-1, -1], [1, 1]]
            Z = signed_count(A, r, a)
            print("a, r, output order", a, r, len(Z))
