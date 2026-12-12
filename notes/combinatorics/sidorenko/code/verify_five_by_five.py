"""Replay the 5 by 5 census. Python 3.11+ standard library. No input."""
from itertools import combinations_with_replacement, permutations

FIVE = range(5)
ALL = 31
PERMS = [tuple(sum(1 << p[i] for i in FIVE if m >> i & 1)
               for m in range(32)) for p in permutations(FIVE)]


def transpose(h):
    return tuple(sum(1 << j for j in FIVE if h[j] >> i & 1)
                 for i in FIVE)


def representatives():
    masks = [m for m in range(32) if 2 <= m.bit_count() <= 4]
    seen = set()
    for h in combinations_with_replacement(masks, 5):
        if h in seen:
            continue
        ht = transpose(h)
        if not all(2 <= m.bit_count() <= 4 for m in ht):
            continue
        for g in (h, ht):
            for p in PERMS:
                seen.add(tuple(sorted(p[m] for m in g)))
        yield h


def connected(h):
    reached = 1
    for _ in FIVE:
        for m in h:
            if reached & m:
                reached |= m
    return reached == ALL


def block(h):
    """Try the block-tree criterion. Construct a tree by maximum-weight growth."""
    for z in range(1, 32):
        u = ALL ^ z
        if sum((m & z).bit_count() for m in h if m & u == u) < z.bit_count():
            continue
        reached = z & -z
        score = 0
        while reached != z:
            w, j = max((sum(m >> i & m >> j & 1 for m in h), j)
                       for i in FIVE if reached >> i & 1
                       for j in FIVE if (z ^ reached) >> j & 1)
            reached |= 1 << j
            score += w
        if score == sum(max(0, (m & z).bit_count() - 1) for m in h):
            return True
    return False


def reflection(h):
    """Test the explicitly listed permutations, with forest boundary."""
    edges = {(i, j + 5) for j in FIVE for i in FIVE if h[j] >> i & 1}
    for swaps in ('12 34 56 78', '23 67', '23 67 89', '34 78',
                  '01 89', '01 78', '34 67', '23 56 78'):
        p = list(range(10))
        for pair in swaps.split():
            i, j = map(int, pair)
            p[i], p[j] = p[j], p[i]
        if {(p[i], p[j]) for i, j in edges} != edges:
            continue
        fixed = {i for i in range(10) if p[i] == i}
        # Every moved pair has one smaller and one larger endpoint.
        if any((i < p[i]) != (j < p[j])
               for i, j in edges if i not in fixed and j not in fixed):
            continue
        while fixed:
            leaves = {i for i in fixed if sum(i in e and set(e) <= fixed
                                              for e in edges) <= 1}
            if not leaves:
                break
            fixed -= leaves
        if not fixed:
            return True
    return False


def label(h):
    return ' '.join(''.join(str(i) for i in FIVE if m >> i & 1) for m in h)


if __name__ == '__main__':
    graphs = list(representatives())
    counts = [len(graphs)]
    for test in (lambda h: not connected(h),
                 lambda h: block(h) or block(transpose(h)), reflection):
        graphs = [h for h in graphs if not test(h)]
        counts.append(len(graphs))
    rows = sorted(map(label, graphs))
    print(counts)
    print(*rows, sep='\n')
    if counts != [316, 311, 15, 5] or rows != sorted([
            '01 02 13 124 034', '01 02 013 124 234', '01 23 024 124 034',
            '01 023 123 024 134', '012 013 024 134 234']):
        raise ArithmeticError('unexpected census')
