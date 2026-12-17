"""Exact controls for Section 7. Python 3.11+, standard library.

The partial matching and deletion enumerations below are small-instance
tests only. The uniform reduction encodes witnesses instead of running
these enumerations. All polynomial lists use ascending degree.
"""
from collections import Counter
from functools import cache
from math import factorial, comb, prod
from random import Random


def parameters(k):
    assert k >= 2 and k % 2 == 0
    g = 2
    while 2**(g-1) < 2*k:
        g += 2
    a, m, u, v = 2*g, k//2, k-1, -k-1
    N = m**(a-1)
    digits = []
    power = u**a
    for j in range(a):
        lo = (N+power-1)//power
        c = lo+((N*pow(power, -1, k+1)-lo) % (k+1))
        N, rem = divmod(N-c*power, v)
        assert rem == 0 and 0 <= N < power
        power //= u
        digits.append(c)
    digits.append(N)
    assert all(0 <= c < 2*k for c in digits)
    value = 0
    power = 1
    for c in digits:
        value = value*u+c*power
        power *= v
    assert value == m**(a-1)
    return g, digits


def block(k):
    g, digits = parameters(k)
    a, b = 2*g, 3*g
    D = [[0]*b for _ in range(b)]
    start = a
    for j in range(a):
        D[j][j] = k-1
        D[j-1 if j else start][j] = -k-1
    for i in range(start+1,b):
        for j in range(start,i+1):
            D[i][j] = -2
    for j,c in enumerate(digits):
        for i in range(g-1):
            if c >> i & 1:
                D[j-1 if j else start][start+1+i] = -2
    assert all((1+x)*(1 if j < a else k) in (-k,1,k)
               for row in D for j,x in enumerate(row))
    return D


def matching_poly(D):
    # Forget rows after their last use.
    b = len(D)
    cols = [list((i,x) for i,x in enumerate(c) if x) for c in zip(*D)]

    states = {(0,0):1}
    for j, col in enumerate(cols):
        future = sum(1 << i for i in range(b) if any(D[i][j+1:]))
        follow = Counter()
        for (mask,l), z in states.items():
            follow[mask & future,l+1] += z
            for i,x in col:
                if not mask >> i & 1:
                    follow[(mask | (1 << i)) & future,l] += z*x
        states = follow
    return [states[0,l] for l in range(b+1)]


def multiply(f, g):
    out = [0]*(len(f)+len(g)-1)
    for i, u in enumerate(f):
        for j, v in enumerate(g):
            out[i+j] += u*v
    return out


def stairs(k, b):
    """Compute each deleted-column matching polynomial by row insertion.

    Conditional on a partial matching, all occupied columns are inside
    the first level of the next Ferrers row. First enumerate these
    matchings, then choose more disjoint edges from the constant part.
    """
    out = []
    for j in range(b+1):
        c = [1]
        for i in range(1,b+1):
            length = i - int(i > j)
            d = c+[0]
            for edges, weight in enumerate(c):
                d[edges+1] += weight*(length-edges)
            c = d
        p = [0]*(b+1)
        for edges, weight in enumerate(c):
            left = b-edges
            for i in range(left+1):
                p[left-i] += (weight*(2*k)**edges * comb(left,i)**2 *
                              factorial(i)*(-k-1)**i)
        out.append(p)
    return out


def coefficients(k, T, P):
    """Invert the two triangular maps, then change the factorial basis."""
    b = len(P)-1
    wanted = [(P[j] - (T*(j+1)*P[j+1] if j < b else 0))*(2*k)**b
              for j in range(b+1)]
    residual = wanted.copy()
    rook = [0]*(b+1)
    for d in reversed(range(b+1)):
        value = residual[d]
        rook[d], rem = divmod(value, (2*k)**(b-d))
        assert not rem
        for i in range(d+1):
            residual[d-i] -= value*comb(d,i)**2*factorial(i)*(-k-1)**i
    mon = [0]*(b+1)
    fall = [1]
    for d, value in enumerate(rook):
        for i, z in enumerate(fall):
            mon[i] += value*z
        fall = multiply(fall, [-d,1])
    w = [0]*(b+1)
    for j in reversed(range(b+1)):
        w[j] = mon[b-j]
        for i in range(j+1):
            mon[b-j+i] -= w[j]*comb(j,i)
    assert not any(mon)
    return w, wanted


def permanent(A):
    rows = [[(j,x) for j,x in enumerate(row) if x] for row in A]
    @cache
    def go(mask):
        i = mask.bit_count()
        if i == len(rows):
            return 1
        return sum(x*go(mask | (1 << j)) for j,x in rows[i] if not mask >> j & 1)
    result = go(0)
    go.cache_clear()
    return result


def deletion_checks(matrices):
    # All matrices are of the same size. Index 0 is the common start.
    d = len(matrices[0])
    N = 1+len(matrices)*(5*d+1)
    A = [[0]*N for _ in range(N)]
    sinks = []
    for i,M in enumerate(matrices):
        first = 1+i*(5*d+1)
        sink = first+d
        sinks.append(sink)
        A[0][first] = A[sink][sink] = 1
        for j,row in enumerate(M):
            x = first+j
            y = sink+1+j
            A[x][x+1] = 1
            A[y][sink+1:sink+1+d] = row
            h = sink+1+d+3*j
            A[x][h] = A[h][x] = A[y][h+1] = A[h+1][y] = 1
            for v,r in enumerate(([-1,-1,1],[-1,-1,1],[1,1,1])):
                A[h+v][h:h+3] = r
    for i,s in enumerate(sinks):
        minor = [row[1:] for j,row in enumerate(A) if j != s]
        assert permanent(minor) == (-2)**d*permanent(matrices[i])


def check(k):
    P = matching_poly(block(k))
    b = len(P)-1
    g = b//3
    assert P[0] == 2**g*(k//2)**(2*g-1)
    deleted = stairs(k,b)
    for T in (1,2,3,6,100001):
        w, target = coefficients(k,T,P)
        assert [sum(x*p[j] for x,p in zip(w,deleted)) for j in range(b+1)] == target
        if T <= 6:
            f = target
            for _ in range(T-1):
                f = multiply(f,P)
            assert sum(factorial(j)*v for j,v in enumerate(f)) == (2*k)**b*P[0]**T
    print("k",k,"order",b,"row and product tests passed")


if __name__ == "__main__":
    assert parameters(6) == (6,[5,8,7,3,2,4,8,5,5,9,10,7,2])
    for k in range(2,4097,2):
        parameters(k)
    for i in (16,32,64,128,256,512):
        for j in (-2,0,2):
            parameters(2**i+j)
    for k in (2,4,6,8,10,14):
        check(k)
    M = [[1,1,0],[1,1,1],[1,1,1],[1,1,0]]
    c = [permanent(M[:i]+M[i+1:]) for i in range(4)]
    assert c == [4,2,2,4]
    for signs, expected in [((1,1,-1,-1),0), ((0,1,1,-1),0),
                            ((1,0,0,-1),0), ((1,1,1,-1),4)]:
        assert sum(x*y for x,y in zip(signs,c)) == expected
    rng = Random(211)
    for d in (1,2,3):
        for _ in range(10):
            deletion_checks([[[rng.randrange(-1,2) for _ in range(d)]
                               for _ in range(d)] for i in range(3)])
    print("2066 digit tests and 90 sink-deletion tests passed")
