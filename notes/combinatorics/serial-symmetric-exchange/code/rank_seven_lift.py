"""Four-column lift for the rank-seven proof. Python 3.11+."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations
import sys

X, C, E = 7, 120, 127
triples = [t for t in range(128) if t.bit_count() == 3]
bit = {t: 1 << j for j, t in enumerate(triples)}
in_set = [sum(bit[t] for t in triples if not t & ~s) for s in range(128)]


def bits(m):
    while m:
        yield m & -m
        m &= m - 1


def classes(left, groups):
    """Loop, new class, or addition to an existing parallel class."""
    if not left:
        yield groups
        return
    b = left & -left
    yield from classes(left ^ b, groups)
    yield from classes(left ^ b, groups + (b,))
    for j in range(len(groups)):
        yield from classes(left ^ b, groups[:j] + (groups[j] | b,) + groups[j+1:])


def matroids():
    """Rank three on X + C, with X a basis and C spanning."""
    for groups in classes(C, (1, 2, 4)):
        # Each triple of different nonloop classes is initially a basis.
        b = sum(bit[x | y | z] for a, d, e in combinations(groups, 3)
                for x in bits(a) for y in bits(d) for z in bits(e))
        lines = [sum(h) for k in range(3, len(groups)+1)
                 for h in combinations(groups, k) if sum(h) & X != X]

        def visit(m, options):
            if not m & in_set[C]:
                return
            yield m
            for j, l in enumerate(options):
                # Two lines may share at most one nonloop class.
                allowed = [p for p in options[j+1:]
                           if sum(bool(l & p & g) for g in groups) <= 1]
                yield from visit(m & ~in_set[l], allowed)

        yield from visit(b, lines)


def representatives(family):
    maps = []
    for a in permutations(bits(X)):
        for b in permutations(bits(C)):
            maps.append([bit[sum(q for j, q in enumerate(a+b) if (t >> j) & 1)]
                         for t in triples])
    seen = set()
    for m in family:
        if m not in seen:
            yield m
            indices = [t.bit_length()-1 for t in bits(m)]
            seen.update(sum(p[i] for i in indices) for p in maps)


def cocircuits(m):
    for i, j in combinations(bits(E), 2):
        d = sum(k for k in bits(E ^ i ^ j) if m & bit[i | j | k])
        if d:
            yield d


def compatible_masks(family):
    """For each cocircuit d of the other matroid, a mask of compatible indices."""
    has = [0]*128
    for i, m in enumerate(family):
        for d in cocircuits(m):
            has[d] |= 1 << i
    masks = [(1 << len(family))-1] * 128
    for d in range(128):
        for h in range(128):
            if (d & h).bit_count() == 1:
                masks[d] &= ~has[h]
    return masks


def compatible(m, masks):
    active = masks[0]
    for d in cocircuits(m):
        active &= masks[d]
    return active


@cache
def reach(common):
    reached = {X}
    for _ in range(3):
        reached |= {t ^ x ^ c for t in reached for x in bits(t & X)
                    for c in bits(C & ~t) if common & bit[t ^ x ^ c]}
    return reached


def opposite_paths():
    """Bits required of T and S for a serial cut between X and C-c."""
    for c in bits(C):
        for i, j, k in permutations(bits(X)):
            for u, v, w in permutations(bits(C ^ c)):
                yield c, bit[j | k | u] | bit[k | u | v], bit[i | v | w] | bit[i | j | w]


def supports(t):
    return tuple(sum(c for c in bits(C) if t & bit[X ^ i ^ c]) for i in bits(X))


def signature(r, t, d, c):
    w = sum(b for b in bits(C) if r & bit[C ^ b])
    if w.bit_count() != 2:
        raise ValueError('An unexpected number of mates')
    rows = list(zip(supports(t), supports(d)))

    def rename(order):
        def name(x):
            return sum(1 << j for j, b in enumerate(order) if b & x)
        return tuple(sorted((name(a), name(y)) for a, y in rows)), name(c)

    return min(rename(p) for p in permutations(bits(C)) if p[0] & w and p[1] & w)


def admissible(rows):
    for a, b in rows:
        if b.bit_count() != 1:
            continue
        # The second support contains all three outside columns.
        # It has exactly two mates, so this is the first support's
        # contribution on the outside columns.
        outside = 2 - (a & b).bit_count()
        if a.bit_count() + outside < 4:
            return False
        for _, d in rows:
            if d.bit_count() == 1 and outside + (a & d).bit_count() == 1:
                return False
    return True


def local_test(answers):
    # The first two columns are the mates. The second cut may use
    # different rows, with the four column labels fixed.
    options = Counter()
    for rows, c in answers:
        for p in ((1, 2, 4, 8), (2, 1, 4, 8), (1, 2, 8, 4), (2, 1, 8, 4)):
            def name(x):
                return sum(p[j] for j in range(4) if (x >> j) & 1)
            moved = tuple(sorted((name(a), name(b)) for a, b in rows))
            options[moved] |= name(c)

    def show(a, b):
        return ''.join('.PQ*'[bool(a & t) + 2*bool(b & t)] for t in (1, 2, 4, 8))

    for rows in sorted({s for s, _ in answers}):
        first = ((3, 15),) + rows
        status = 'degrees'
        if admissible(rows):
            # A singleton in a column must occur on every outside row
            # in the same support.
            mandatory = tuple(sum(t for t in (1, 2, 4, 8)
                                  if sum(bool(row[j] & t) for row in first) == 1)
                              for j in (0, 1))
            possible = 0
            for other, mask in options.items():
                if admissible(other) and all(
                    row in rows or all(row[j] & mandatory[j] == mandatory[j] for j in (0, 1))
                    for row in other
                ):
                    possible |= mask
            status = 'remaining' if possible == 3 else 'second cut'
        print(*(show(a, b) for a, b in first), options[rows], status)


def search():
    all_m = list(matroids())
    uniform = [m for m in all_m if m & in_set[C] == in_set[C]]
    representatives_r = list(representatives(all_m))
    print('rank-three matroids, representatives, uniform', len(all_m), len(representatives_r), len(uniform))
    m1 = compatible_masks(uniform)
    m2 = compatible_masks(all_m)
    paths = list(opposite_paths())
    contains = {b: sum(1 << i for i, m in enumerate(uniform) if m & b == b)
                for b in {p for _, p, _ in paths} | {q for _, _, q in paths}}
    counters = Counter()
    answers = set()
    for r in representatives_r:
        possible = m1[0]
        for c, p, _ in paths:
            if r & bit[C ^ c] and r & p == p:
                possible &= ~contains[p]  # a chain all the way into C in R,S
        if not possible:
            continue
        for j in bits(compatible(r, m1)):
            t = uniform[j.bit_length()-1]
            choices = {c: 0 for c in bits(C) if r & bit[C ^ c]}
            for c, p, q in paths:
                if c in choices and t & p == p:
                    choices[c] |= contains[q]
            s_mask = 0
            for value in choices.values():
                s_mask |= value
            for i in bits(s_mask & possible):
                s = uniform[i.bit_length()-1]
                counters['triples'] += 1
                after = reach(r & s)
                for h in bits(compatible(s, m2)):
                    d = all_m[h.bit_length()-1]
                    counters['quadruples'] += 1
                    if any(not (a & b) and (a | b) & X == X for a in reach(d & t) for b in after):
                        continue
                    counters['failures'] += 1
                    for c, mask in choices.items():
                        if i & mask:
                            answers.add(signature(r, t, d, c))
    print('triples, quadruples, failures', *(counters[k] for k in ('triples','quadruples','failures')))
    local_test(answers)


def patterns():
    from rank_six import bad_patterns, basis_graphs
    for matrix in sorted(bad_patterns(basis_graphs())):
        cells = sum(matrix, ())
        print(*(sum(1 << j for j, x in enumerate(cells) if x & k) for k in (1, 2)))


if __name__ == '__main__':
    if sys.argv[1:] == ['--patterns']:
        patterns()
    else:
        search()
