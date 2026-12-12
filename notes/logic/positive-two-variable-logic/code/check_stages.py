"""Check the alternating-stage construction on a two-state machine."""
from collections import Counter
from functools import lru_cache
from itertools import zip_longest


def payload(index, odd):
    # A blank tape with the head oscillating over cells 0 and 1.
    return ['a'] * (2*index + odd) + [':'] + (
        ['q0'] if index % 2 == 0 else ['blank', 'q1']
    ) + ['$']


def stage(lower, index, final, r, m):
    side = 'A' if lower else 'B'
    tag = index % 3
    odd = not lower and final
    if lower:
        payload_letters = payload(index, odd)
    else:
        payload_letters = list(zip_longest(
            payload(index-1, odd), payload(index, odd), fillvalue='pad'
        ))
    def sym(kind, value=0):
        return (side, tag, kind, value, odd)
    gap = [sym('e')] * (10*r+11)
    k = 1 if lower else -1
    packets = [sym('cell', value) for value in payload_letters]
    cycle = gap.copy()
    for i in range(3):
        cycle.append(sym('h', (index + k*i) % 3))
        cycle.extend(packets)
        cycle.extend(gap)
    unit = cycle + [sym('s')] + gap
    return unit * (2*m+4) + cycle, (m+2)*len(unit), len(unit)


@lru_cache(None)
def ok(a, b):
    if a is None or b is None:
        return a is b
    if a[0] in ('u', 'end'):
        return (b[:3] == ('B', (a[1]+1)%3, 's') and
                (a[0] == 'u' or b[4]))
    if b[0] == 'v':
        return a[:3] == ('A', b[1], 's')
    if a[0] == 'x':
        return b[0] == 'B' and b[4]
    if b[0] == 'y':
        return a[:2] == ('A', 0)
    assert a[0] == 'A' and b[0] == 'B'
    j = (b[1] - a[1]) % 3
    if j == 2:
        return False
    if b[2] == 'h':
        return a[2:] == ('h', b[3], False)
    if b[2] == 'cell':
        value = b[3][1-j]
        if value != 'pad':
            return a[2:] == ('cell', value, False)
    return a[2] in ('e', 's')


def below(u, v):
    return all(ok(a,b) for a,b in zip(u,v,strict=True))


def windows(word, r):
    z = [None]*r + word + [None]*r
    return [tuple(z[i:i+2*r+1]) for i in range(len(word))]


def sorted_labels(seq):
    return list(dict.fromkeys(seq))


def row(lower, n, r, m, dummies):
    w = [] if lower else [('y',)]*dummies
    stages, switches = {}, {}
    for i in (range(n) if lower else range(1,n+1)):
        if not lower:
            switches[i-1] = len(w)
            w.append(('v', (i-1)%3))
        raw, cut, period = stage(lower, i, i==n, r, m)
        stages[i] = len(w), len(w)+cut, len(w)+len(raw), period
        w.extend(raw)
        if lower:
            switches[i] = len(w)
            w.append(('end' if i==n-1 else 'u', i%3))
    if lower:
        w.extend([('x',)]*dummies)
    z = windows(w,r)
    halves = {}
    for i,(left,cut,right,period) in stages.items():
        alpha = sorted_labels(z[cut:cut+period])
        for p in range(-m,m):
            assert set(z[cut+p*period:cut+(p+1)*period]) == set(alpha)
        halves[i] = z[left:cut], z[cut:right], alpha
    return (z, halves, {i:[z[x]] for i,x in switches.items()})


def verify_types(u,v,m):
    names = {}
    def intern(a):
        return names.setdefault(a,len(names))
    def refine(w):
        left = 0
        counts = Counter(w)
        right = sum(1 << i for i in counts)
        out = []
        for t in w:
            counts[t] -= 1
            if not counts[t]:
                right &= ~(1 << t)
            out.append(intern((t, left, right)))
            left |= 1 << t
        return out
    u, v = list(map(intern,u)), list(map(intern,v))
    assert set(u) == set(v)
    for _ in range(m-1):
        names = {}
        u, v = refine(u), refine(v)
        assert set(u) == set(v)
    return len(names)


def fill(opposite, alphabet, lower):
    memo = {}
    result = []
    for z in opposite:
        if z not in memo:
            memo[z] = [a for a in alphabet if (
                below(a,z) if lower else below(z,a)
            )]
        options = memo[z]
        assert options, (z,lower)
        result.append(options[len(result) % len(options)])
    return result


def test(n,r,m):
    assert 2*(n-1)>2*r+2
    rawb, bcut, _ = stage(False,n,True,r,m)
    _, acut, _ = stage(True,0,False,r,m)
    ylen = acut + 2*r
    xlen = len(rawb) - bcut + 2*r
    U,A,u = row(True,n,r,m,xlen)
    V,B,v = row(False,n,r,m,ylen)
    F = A[0][0].copy()
    G = V[:acut]
    for i in range(n):
        upper = (V[acut:ylen] if i==0 else B[i][1]) + v[i] + B[i+1][0]
        F.extend(fill(upper,A[i][2],True))
        G.extend(upper)
        lower = A[i][1] + u[i] + (
            U[-xlen:-xlen+2*r] if i==n-1 else A[i+1][0]
        )
        G.extend(fill(lower,B[i+1][2],False))
        F.extend(lower)
    F.extend(U[-xlen+2*r:])
    G.extend(B[n][1])
    assert all(below(a,b) for a,b in zip(F,G,strict=True))
    tx = verify_types(U,F,m)
    ty = verify_types(V,G,m)
    print(f'r={r} m={m} N={n}: physical {len(U)},{len(V)} formal {len(F)} types {tx},{ty} PASS')
    return len(F)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    total = sum(test(r+3,r,m) for r in range(1,6) for m in (1,2,3,4))
    print('Total compared window pairs:',total)
