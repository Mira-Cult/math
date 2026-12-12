"""Support test for a designated two-row cut in ranks four and five."""
from itertools import combinations, combinations_with_replacement, product

from rank_six import bad_patterns, basis_graphs


def supports(row):
    return tuple(sum(1 << j for j, entry in enumerate(row) if entry & bit)
                 for bit in (1, 2))


def compatible(first, second):
    return (all((p | q).bit_count() >= 3 for p, q in zip(first, second))
            and (first[0] & second[1]).bit_count() != 1
            and (first[1] & second[0]).bit_count() != 1)


def forced(first, second, a, b):
    if 3 not in (first[a], first[b], second[a], second[b]):
        return False
    for bit in (1, 2):
        if bool(first[a] & second[b] & bit) == bool(first[b] & second[a] & bit):
            return False
    return True


def indices(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length() - 1
        bits -= low


def search(n, bad):
    rows = [row for row in product(range(4), repeat=n)
            if 3 in row and min(x.bit_count() for x in supports(row)) >= 2]
    m = len(rows)
    index = {row: i for i, row in enumerate(rows)}
    pq = list(map(supports, rows))
    allowed = [sum(1 << j for j in range(m) if compatible(x, pq[j])) for x in pq]
    later = [allowed[i] & (-1 << i) for i in range(m)]

    # For each column pair, index the bad arrays on the complementary columns
    # by all but their last row. Use a bit set for the possible last rows.
    finish = {}
    for a, b in combinations(range(n), 2):
        words = [tuple(row[j] for j in range(n) if j not in (a, b)) for row in rows]
        matches = {}
        for i, word in enumerate(words):
            matches[word] = matches.get(word, 0) | (1 << i)
        extend = {}
        for pattern in bad:
            x = pattern[:-1]
            extend[x] = extend.get(x, 0) | matches.get(pattern[-1], 0)
        finish[a, b] = words, extend

    def columns_valid(matrix):
        columns = list(zip(*matrix))
        if any(c not in index for c in columns):
            return False
        return all(allowed[index[c]] >> index[d] & 1 for c, d in combinations(columns, 2))

    starts = hits = survivors = 0
    for extra in combinations_with_replacement(product(range(4), repeat=2), n - 2):
        first, second = zip(*sorted(((1, 2), (2, 1), *extra)))
        if first not in index or second not in index:
            continue
        i, j = index[first], index[second]
        if not allowed[i] >> j & 1:
            continue
        starts += 1
        required = [test for (a, b), test in finish.items() if forced(first, second, a, b)]
        rest = allowed[i] & allowed[j]

        def visit(prefix, choices):
            nonlocal hits, survivors
            if len(prefix) < n - 3:
                for k in indices(choices):
                    visit(prefix + (k,), choices & later[k])
                return
            for words, extend in required:
                choices &= extend.get(tuple(words[z] for z in prefix), 0)
                if not choices:
                    return
            for k in indices(choices):
                hits += 1
                matrix = (first, second) + tuple(rows[z] for z in prefix + (k,))
                if columns_valid(matrix):
                    survivors += 1

        visit((), rest)
    return m, starts, hits, survivors


if __name__ == '__main__':
    pairs = {((1, 2), (2, 1)), ((2, 1), (1, 2))}
    triples = bad_patterns(basis_graphs())
    print('rank, rows, starts, after local tests, after transpose tests')
    for rank, patterns in ((4, pairs), (5, triples)):
        counts = search(rank, patterns)
        print(rank, *counts)
        if counts[-1]:
            raise ValueError('A support array survives')
