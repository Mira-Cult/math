"""A finite test for the six-row support obstruction, Python 3.11+."""
from itertools import combinations, permutations, product


def basis_graphs():
    """Forward and reverse exchange graphs on disjoint rank-three bases."""
    x, y = 7, 56                   # ground set represented by six bits
    cells = [1 << i | 1 << (3 + j) for i in range(3) for j in range(3)]
    triples = [x, y] + [x ^ p for p in cells] + [y ^ p for p in cells]
    assert len(set(triples)) == 20
    # For each ordered pair of bases and each element leaving the first,
    # record the possible replacements that the basis axiom requires.
    tests = []
    for i, a in enumerate(triples):
        for j, b in enumerate(triples):
            for e in [1 << h for h in range(6) if (a & ~b) >> h & 1]:
                targets = sum(1 << triples.index(a ^ e ^ (1 << h))
                              for h in range(6) if (b & ~a) >> h & 1)
                if targets != 1 << j:
                    tests.append((1 << i | 1 << j, targets))

    def passes(family):
        for premise, targets in tests:
            if family & premise == premise and not family & targets:
                return False
        return True

    return [(u, v) for u in range(512) for v in range(512)
            if passes(3 | u << 2 | v << 11)]


def bad_patterns(graphs):
    """Return the original single-swap supports of all nonserial pairs."""
    disjoint = [sum(1 << j for j in range(9)
                    if i // 3 != j // 3 and i % 3 != j % 3)
                for i in range(9)]
    endings = [0] * 512
    for g in range(512):
        for i in range(9):
            if g >> i & 1:
                endings[g] |= disjoint[i]

    bad = set()
    for u, v in graphs:
        for w, z in graphs:
            if endings[u & w] & v & z:
                continue
            entries = tuple((u >> i & 1) + 2 * (w >> i & 1) for i in range(9))
            bad.add((entries[:3], entries[3:6], entries[6:]))
    return bad


def search(bad):
    def support(row, bit):
        return sum(1 << j for j, x in enumerate(row) if x & bit)

    rows = sorted(r for r in product(range(4), repeat=6)
                  if 3 in r and all(support(r, b).bit_count() >= 3 for b in (1, 2)))
    n = len(rows)
    count = [0] * 7
    complete = []
    index = {r: i for i, r in enumerate(rows)}
    p = [support(r, 1) for r in rows]
    q = [support(r, 2) for r in rows]
    # Sorted order of rows and of columns is attainable simultaneously
    # by taking the lexicographically least matrix up to permutations.
    compatible = [sum(1 << j for j in range(i, n)
                      if (p[i] | p[j]).bit_count() >= 4
                      and (q[i] | q[j]).bit_count() >= 4
                      and (p[i] & q[j]).bit_count() != 1
                      and (q[i] & p[j]).bit_count() != 1)
                  for i in range(n)]
    ordered = [sum(1 << j for j, r in enumerate(rows) if r[h] <= r[h + 1])
               for h in range(5)]

    # Bits in each mask index future rows by their positions in rows.
    # For each column triple and projected first two rows, record all
    # full third rows that complete a bad pattern on those columns.
    masks = []
    for columns in combinations(range(6), 3):
        restriction = [tuple(r[h] for h in columns) for r in rows]
        by_value = {}
        for i, r in enumerate(restriction):
            by_value[r] = by_value.get(r, 0) | (1 << i)
        extend = {}
        for a, b, c in bad:
            extend[a, b] = extend.get((a, b), 0) | by_value.get(c, 0)
        masks.append((restriction, extend))

    def third(i, j):
        """Union over all 20 possible column triples."""
        possible = 0
        for r, extend in masks:
            possible |= extend.get((r[i], r[j]), 0)
        return possible

    def visit(prefix, allowed, ties):
        count[len(prefix)] += 1
        if len(prefix) == 6:
            matrix = tuple(rows[i] for i in prefix)
            transpose = tuple(zip(*matrix))
            for row in transpose:
                if row not in index:
                    return
            columns = tuple(index[row] for row in transpose)
            for i, j in combinations(columns, 2):
                if not compatible[i] >> j & 1:
                    return
            for i, j, k in combinations(columns, 3):
                if ((p[i] | p[j] | p[k]).bit_count() < 5 or
                    (q[i] | q[j] | q[k]).bit_count() < 5 or
                    not third(i, j) >> k & 1):
                    return
            complete.append(matrix)
            return
        # Ties restrict the next row only. Pass the permanent constraints
        # separately, since a later row need not respect a broken tie.
        choices = allowed
        for h in ties:
            choices &= ordered[h]
        while choices:
            bit = choices & -choices
            choices -= bit
            i = bit.bit_length() - 1
            if any((p[i] | p[j] | p[k]).bit_count() < 5 or
                   (q[i] | q[j] | q[k]).bit_count() < 5
                   for j, k in combinations(prefix, 2)):
                continue
            # Keep the selected row available again when the conditions allow.
            follow = allowed & compatible[i]
            tied = [h for h in ties if rows[i][h] == rows[i][h + 1]]
            for j in prefix:
                follow &= third(j, i)
            visit(prefix + (i,), follow, tied)

    start = (1 << n) - 1
    visit((), start, range(5))
    return n, count, complete


def cycle_entry(i, j):
    if i == j:
        return 3
    return 1 if (i - j) % 6 in (1, 5) else 2


def matches_cycle(matrix):
    """Test equivalence to the cycle up to row and column permutations and duality."""
    if any(row.count(3) != 1 for row in matrix):
        return False
    for order in permutations(range(6)):
        columns = [matrix[i].index(3) for i in order]
        if len(set(columns)) != 6:
            return False
        for change in ((0, 1, 2, 3), (0, 2, 1, 3)):
            if all(change[matrix[order[i]][columns[j]]] == cycle_entry(i, j)
                   for i in range(6) for j in range(6)):
                return True
    return False


def test_path():
    """Both supports have a unique matching on every indicated segment."""
    for a, b in [('012354', '051234'), ('453210', '432150')]:
        for k in (1, 2, 3):
            for bit in (1, 2):
                count = sum(all(cycle_entry(int(i), int(j)) & bit
                                for i, j in zip(a[:k], perm))
                            for perm in permutations(b[:k]))
                if count != 1:
                    return False
    return True


if __name__ == '__main__':
    graphs = basis_graphs()
    print('rank-three matroids', len(graphs))
    bad = bad_patterns(graphs)
    print('bad support patterns', len(bad))
    n, counts, complete = search(bad)
    print('possible rows', n)
    print('prefix counts', counts)
    print('survivors', len(complete))
    if not all(matches_cycle(matrix) for matrix in complete):
        raise ValueError('A different support survives')
    if not test_path():
        raise ValueError('The given path fails the unique matching check')
    print('Every survivor is the cycle up to relabeling and duality')
    print('All indicated matching counts equal one')
