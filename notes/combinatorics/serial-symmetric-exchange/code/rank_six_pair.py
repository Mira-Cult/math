"""Generate input for rank_six_pair.cpp. Python 3.11+."""
from functools import cache
from itertools import combinations, combinations_with_replacement, product

from rank_six import bad_patterns, basis_graphs


def bits(indices):
    return sum(1 << i for i in indices)


pairs = [bits(k) for k in combinations(range(6), 2)]
triples = [bits(k) for k in combinations(range(6), 3)]
spanning = [bits(i for i, h in enumerate(triples) if k & h == k) for k in pairs]


def profiles():
    """The first two rows, up to column order, row swap and duality."""
    flip = (0, 2, 1, 3)
    for columns in combinations_with_replacement(product(range(4), repeat=2), 6):
        if min(tuple(sorted((b, a) for a, b in columns)),
               tuple(sorted((flip[a], flip[b]) for a, b in columns)),
               tuple(sorted((flip[b], flip[a]) for a, b in columns))) < columns:
            continue
        p, q, r, s = (bits(j for j, value in enumerate(row) if value & bit)
                      for row in zip(*columns) for bit in (1, 2))
        if (p & q and r & s and min(t.bit_count() for t in (p, q, r, s)) >= 2
                and (p | r).bit_count() >= 3 and (q | s).bit_count() >= 3
                and (p & s).bit_count() != 1 and (q & r).bit_count() != 1):
            yield p, q, r, s


def partitions(mask):
    if not mask:
        yield ()
        return
    b = mask & -mask
    for groups in partitions(mask ^ b):
        yield (b,) + groups
        for i, g in enumerate(groups):
            yield groups[:i] + (g | b,) + groups[i+1:]


@cache
def covers(pair_mask):
    """Mask of column triples containing at least one listed pair."""
    covered = 0
    for i, t in enumerate(spanning):
        if pair_mask >> i & 1:
            covered |= t
    return covered


@cache
def projections(p, r):
    """Lines on B and the two fixed rows (bits 6 and 7), and bases on B."""
    loops = 63 ^ (p | r)
    fixed = (loops | 64 | (p & ~r), loops | 128 | (r & ~p))
    result = []
    for groups in partitions(p & r):
        lines = fixed + tuple(loops | g for g in groups)
        if any(t.bit_count() > 5 for t in lines):
            continue
        bases = bits(i for i, k in enumerate(pairs) if all(k & ~t for t in lines))
        result.append((lines, bases))
    return result


def generate():
    for p, q, r, s in profiles():
        visible = (p & q) | (r & s)
        hits = bits(i for i, k in enumerate(pairs) if k & visible)
        for lp, a in projections(p, r):
            for lq, b in projections(q, s):
                if any((u | v).bit_count() == 7 for u in lp for v in lq):
                    continue
                serial = a & b & hits
                if serial and covers(a) & covers(b) & ~covers(serial):
                    yield p, q, r, s, a, b


if __name__ == '__main__':
    patterns = sorted(bad_patterns(basis_graphs()))
    print(len(patterns))
    for matrix in patterns:
        print(*(sum(v << (2*i) for i, v in enumerate(c)) for c in zip(*matrix)))
    count = 0
    for data in generate():
        print(*data)
        count += 1
    print(-1, count)
