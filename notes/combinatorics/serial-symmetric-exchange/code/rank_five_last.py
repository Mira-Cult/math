"""Support test for a prescribed last element in rank five, Python 3.11+."""
from itertools import combinations, product

from rank_six import bad_patterns, basis_graphs


def indices(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length() - 1
        bits -= low


def supports(row):
    return tuple(sum(1 << j for j, x in enumerate(row) if x & bit)
                 for bit in (1, 2))


def compatible(r, s):
    return (all((x | y).bit_count() >= 4 for x, y in zip(r, s))
            and (r[0] & s[1]).bit_count() != 1
            and (s[0] & r[1]).bit_count() != 1)


def cover(r, s, t):
    return all(x | y | z == 31 for x, y, z in zip(r, s, t))


def forced(first, row, a, b):
    """Exactly one perfect matching in each of the two support graphs."""
    for bit in (1, 2):
        direct = bool(first[a] & row[b] & bit)
        crossed = bool(first[b] & row[a] & bit)
        if direct == crossed:
            return False
    return True


def search(first, bad):
    f = supports(first)
    rows = []
    for row in product(range(4), repeat=5):
        p, q = supports(row)
        if 3 not in row or min(p.bit_count(), q.bit_count()) < 3:
            continue
        if not (p & f[1] & ~f[0] and q & f[0] & ~f[1]):
            continue
        if compatible(f, (p, q)):
            rows.append(row)

    # Order the four ordinary rows and order columns with equal prefixes.
    supports_list = [supports(row) for row in rows]
    n = len(rows)
    later = [sum(1 << j for j in range(i, n)
                 if compatible(s, supports_list[j]) and cover(f, s, supports_list[j]))
             for i, s in enumerate(supports_list)]
    third = [[sum(1 << k for k in indices(later[j])
                  if cover(supports_list[i], supports_list[j], supports_list[k]))
              if later[i] >> j & 1 else 0 for j in range(n)] for i in range(n)]
    ties = [sum(1 << j for j in range(4) if row[j] == row[j + 1])
            for row in rows + [first]]
    ordered = [sum(1 << i for i, row in enumerate(rows)
                   if all(row[j] <= row[j + 1] for j in indices(t)))
               for t in range(16)]

    # The ten bits of each mask index the column pairs. The corresponding
    # three-by-three tests use the complementary columns.
    pairs = list(combinations(range(5), 2))
    needed = sum(1 << k for k, (a, b) in enumerate(pairs)
                 if (first[a] == 3) != (first[b] == 3))
    required = [sum(1 << k for k, (a, b) in enumerate(pairs)
                    if 3 in (first[a], first[b]) and forced(first, row, a, b))
                for row in rows]
    restrictions = [[tuple(row[j] for j in range(5) if j not in pair)
                     for row in rows] for pair in pairs]

    def mask(i, j, k):
        return sum(1 << h for h, cols in enumerate(restrictions)
                   if (cols[i], cols[j], cols[k]) in bad)

    candidates = after_forcing = survivors = 0
    for a in indices(ordered[ties[-1]]):
        u = ties[-1] & ties[a]
        for b in indices(later[a] & ordered[u]):
            v = u & ties[b]
            allowed = later[a] & later[b] & third[a][b]
            for c in indices(allowed & ordered[v]):
                w = v & ties[c]
                choices = allowed & later[c] & third[a][c] & third[b][c] & ordered[w]
                if not choices:
                    continue
                abc = mask(a, b, c)
                for d in indices(choices):
                    candidates += 1
                    if required[d] & ~abc:
                        continue
                    abd = mask(a, b, d)
                    if required[c] & ~abd:
                        continue
                    acd = mask(a, c, d)
                    if required[b] & ~acd:
                        continue
                    bcd = mask(b, c, d)
                    if required[a] & ~bcd:
                        continue
                    after_forcing += 1
                    if not needed & ~(abc | abd | acd | bcd):
                        survivors += 1
    return n, candidates, after_forcing, survivors


if __name__ == '__main__':
    bad = bad_patterns(basis_graphs())
    print('first row, possible rows, candidates, after forcing, survivors')
    for first in ('01233', '11223', '12233', '12333'):
        counts = search(tuple(map(int, first)), bad)
        print(first, *counts)
        if counts[-1]:
            raise ValueError('A support array survives')
