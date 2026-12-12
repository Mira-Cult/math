"""Two finite inequalities for the characteristic-two witness on 12 vertices."""

from collections import Counter
from itertools import product

FACES = tuple(
    frozenset(map(int, word)) for word in ("021", "0542", "015", "123", "1345", "243")
)
VERTEX = (0, 9, 1)
PAIR = ((5, 3, 5), (3, 0, 2), (5, 2, 6))
POINT_CELLS = (0, 1, 1, 0, 2, 2)
FACE_CELLS = (2, 1, 0, 2, 1, 0)


def partitions(prefix=(0,)):
    """Restricted growth strings for partitions of the six points."""
    if len(prefix) == 6:
        yield prefix
        return
    for block in range(max(prefix) + 2):
        yield from partitions(prefix + (block,))


def quotient_rank(indices, coarse, fine):
    """Pivots available when variables on indices remain to be chosen."""
    a = len({coarse[i] for i in indices})
    b = len({fine[i] for i in indices})
    return 3 if a >= 3 else a + int(b > a)


def minimum_cost(coarse, fine):
    # Cost of processing a set of remaining faces in the best order.
    best = [0]
    unions = [frozenset()]
    for mask in range(1, 1 << len(FACES)):
        candidates = []
        union = frozenset()
        for j, face in enumerate(FACES):
            if mask & (1 << j):
                rest = mask ^ (1 << j)
                overlap = face & unions[rest]
                charge = len(overlap) - quotient_rank(overlap, coarse, fine)
                candidates.append(charge + best[rest])
                union = union | face
        best.append(min(candidates))
        unions.append(union)
    return best[-1]


def check_profiles():
    strings = list(partitions())
    assert len(strings) == 203
    gaps = Counter()
    for coarse in strings:
        for fine in strings:
            if len(set(zip(coarse, fine))) != len(set(fine)):
                continue
            cost = 12 - len(set(coarse)) - len(set(fine))
            gap = cost - minimum_cost(coarse, fine)
            if len(set(coarse)) == 6:
                assert gap == 0
            else:
                assert gap >= 1
            gaps[gap] += 1
    assert sum(gaps.values()) == 2471
    print("Profile count by saving", sorted(gaps.items()))


def check_penalty():
    best = None
    minimizers = []
    # Once the point cells are given, each face can minimize separately.
    for rows in product(range(3), repeat=6):
        total = sum(VERTEX[a] for a in rows)
        options = []
        for face in FACES:
            charge = [VERTEX[b] + sum(PAIR[rows[i]][b] for i in face) for b in range(3)]
            total += min(charge)
            options.append(tuple(b for b in range(3) if charge[b] == min(charge)))
        if best is None or total < best:
            best = total
            minimizers.clear()
        if total == best:
            minimizers.extend((rows, cols) for cols in product(*options))
    assert best == 98
    assert minimizers == [(POINT_CELLS, FACE_CELLS)]
    print("Minimum penalty", best, "with unique cells", *minimizers)


if __name__ == "__main__":
    check_profiles()
    check_penalty()
