"""A finite test for prescribing the last exchange in rank six, Python 3.11+."""
from functools import lru_cache
from itertools import combinations, permutations, product

from rank_six import bad_patterns, basis_graphs


def bad_first(graphs):
    """Local nonserial arrays when the first row must move first."""
    patterns = set()
    for p, p_back in graphs:
        for q, q_back in graphs:
            first = p & q & 7
            last = p_back & q_back
            if any(first >> i & 1 and last >> j & 1 and i != j % 3
                   for i in range(3) for j in range(3, 9)):
                continue
            entries = tuple((p >> i & 1) + 2 * (q >> i & 1) for i in range(9))
            patterns.add((entries[:3], entries[3:6], entries[6:]))
    return patterns


def forced_path(matrix):
    """Try to certify a path starting in row zero by unique matchings."""
    def unique(rows, cols):
        for bit in (1, 2):
            if sum(all(matrix[x][y] & bit for x, y in zip(rows, order))
                   for order in permutations(cols)) != 1:
                return False
        return True

    def two_steps(rows, cols, start):
        return any(matrix[i][j] == 3 and unique((i, k), (j, b))
                   for i, k, _ in permutations(rows) if not start or i == 0
                   for j, b, _ in permutations(cols))

    for a, b in combinations(range(1, 6), 2):
        x = (0, a, b)
        r = tuple(i for i in range(6) if i not in x)
        for y in combinations(range(6), 3):
            s = tuple(j for j in range(6) if j not in y)
            if not (unique(x, y) or unique(r, s)):
                continue
            if two_steps(x, y, True) and two_steps(r, s, False):
                return True
    return False


def indices(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length() - 1
        bits -= low


def support(row, bit):
    return sum(1 << j for j, entry in enumerate(row) if entry & bit)


class Search:
    def __init__(self):
        self.rows = [row for row in product(range(4), repeat=6)
                     if 3 in row and all(support(row, bit).bit_count() >= 3
                                         for bit in (1, 2))]
        self.index = {row: i for i, row in enumerate(self.rows)}
        self.all = (1 << len(self.rows)) - 1
        self.p = p = [support(row, 1) for row in self.rows]
        self.q = q = [support(row, 2) for row in self.rows]
        self.pairs = [self.mask(lambda j: (p[i] | p[j]).bit_count() >= 4
                                 and (q[i] | q[j]).bit_count() >= 4
                                 and (p[i] & q[j]).bit_count() != 1
                                 and (q[i] & p[j]).bit_count() != 1)
                      for i in range(len(self.rows))]

        # For each union already achieved in a single bit, which future rows
        # give union size at least five or six?
        self.grow = {(t, bit, old): self.mask(lambda i: (old | values[i]).bit_count() >= t)
                     for t in (5, 6) for bit, values in ((1, p), (2, q))
                     for old in range(64)}
        self.ties = [sum(1 << i for i in range(5) if row[i] == row[i + 1])
                     for row in self.rows]
        self.ordered = [self.mask(lambda i: all(self.rows[i][j] <= self.rows[i][j+1]
                                               for j in indices(ties)))
                        for ties in range(32)]

    def mask(self, condition):
        return sum(1 << i for i in range(len(self.rows)) if condition(i))

    def prepare(self, patterns, transposed):
        self.transposed = transposed
        # In transpose mode, column zero is f and must not be used here.
        self.tests = []
        for cols in combinations(range(int(transposed), 6), 3):
            words = [tuple(row[j] for j in cols) for row in self.rows]
            values = {}
            for i, word in enumerate(words):
                values[word] = values.get(word, 0) | (1 << i)
            extend = {}
            for x, y, z in patterns:
                extend[x, y] = extend.get((x, y), 0) | values.get(z, 0)
            self.tests.append((words, extend))
        self.third.cache_clear()

    @lru_cache(maxsize=200000)
    def third(self, i, j):
        """Possible third row for a triple required to contain a pattern."""
        possible = 0
        for words, extend in self.tests:
            possible |= extend.get((words[i], words[j]), 0)
        return possible

    def finish(self, prefix):
        self.complete += 1
        array = tuple(self.rows[i] for i in prefix)
        other = tuple(zip(*array))
        if any(row not in self.index for row in other):
            return
        ids = [self.index[row] for row in other]
        if not all(self.pairs[i] >> j & 1 for i, j in combinations(ids, 2)):
            return
        self.after += 1
        if not forced_path(other if self.transposed else array):
            self.left += 1

    def visit(self, prefix, ties, allowed):
        d = len(prefix)
        kind = self.order[d]
        for i in indices(allowed[kind] & self.ordered[ties]):
            if d == 5:
                self.finish(prefix + (i,))
                continue
            common = self.pairs[i]
            for j in prefix:
                common &= self.grow[5, 1, self.p[i] | self.p[j]]
                common &= self.grow[5, 2, self.q[i] | self.q[j]]
            for j, k in combinations(prefix, 2):
                common &= self.grow[6, 1, self.p[i] | self.p[j] | self.p[k]]
                common &= self.grow[6, 2, self.q[i] | self.q[j] | self.q[k]]
            future = [common & allowed[0], common & allowed[1]]
            # Sort within each kind, allowing equal rows.
            future[kind] &= -1 << i
            remaining = self.order[d+1:]
            for pos, j in enumerate(prefix):
                need = self.target - kind - self.order[pos]
                if need in remaining:
                    future[need] &= self.third(j, i)
            if all(future[t] for t in remaining):
                self.visit(prefix + (i,), ties & self.ties[i], future)

    def run(self, order, target, ties, allowed):
        self.order, self.target = order, target
        self.complete = self.after = self.left = 0
        self.visit((), ties, allowed)
        print(''.join(map(str, order)), self.complete, self.after, self.left)
        if self.left:
            raise ValueError('A support array survives')


if __name__ == '__main__':
    graphs = basis_graphs()
    ordinary = bad_patterns(graphs)
    special = bad_first(graphs)
    print('local pattern counts', len(ordinary), len(special))
    search = Search()
    print('order, complete arrays, after opposite checks, survivors')
    # Row mode. The first row is f and the other rows have kind zero.
    search.prepare(special, False)
    many = search.mask(lambda i: search.rows[i].count(3) >= 4)
    search.run((1, 0, 0, 0, 0, 0), 1, 31, [search.all, many])
    # Transpose mode. Rows from W have kind one. The five columns other
    # than f are sorted, so the initial tie mask omits the low bit.
    search.prepare({tuple(zip(*x)) for x in ordinary}, True)
    w = search.mask(lambda i: search.rows[i][0] == 3)
    for order in ((0, 0, 0, 0, 0, 1), (1, 0, 0, 1, 0, 0), (1, 1, 0, 1, 0, 0)):
        search.run(order, sum(order) - 1, 30, [search.all ^ w, w])
