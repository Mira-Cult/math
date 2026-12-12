"""Finite checks of examples from the positive two-variable logic note. Run with assertions enabled."""

from collections import deque
from functools import cache
from itertools import product
from math import comb

from product_separator import Pair, Product, below, separate


def aligned(u: Product, v: Product) -> bool:
    """Direct product of the two pattern automata, omitting gap-gap loops."""
    m, n = len(u.marks), len(v.marks)
    states = {(0, 0)}
    for i, j in product(range(m + 1), range(n + 1)):
        if (i, j) not in states:
            continue
        if i < m and any(below(u.marks[i], c) for c in v.gaps[j]):
            states.add((i + 1, j))
        if j < n and any(below(c, v.marks[j]) for c in u.gaps[i]):
            states.add((i, j + 1))
        if i < m and j < n and below(u.marks[i], v.marks[j]):
            states.add((i + 1, j + 1))
    return (m, n) in states


def product_cases():
    """All products on one predicate with up to two marks."""
    gaps = (frozenset(), frozenset({0}), frozenset({1}), frozenset({0, 1}))
    words = [w for n in range(6) for w in product(range(2), repeat=n)]
    samples = {}
    for m in range(3):
        for marks in product(range(2), repeat=m):
            for sets in product(gaps, repeat=m + 1):
                p = Product(marks, sets)
                samples[p] = [w for w in words if p.accepts(w)]
    pairs = sentences = 0
    for u, v in product(samples, repeat=2):
        result = separate(u, v)
        assert isinstance(result, Pair) == aligned(u, v), (u, v, result)
        if isinstance(result, Pair):
            assert u.accepts(result.lower) and v.accepts(result.upper)
            assert all(below(x, y) for x, y in zip(result.lower, result.upper, strict=True))
            pairs += 1
        else:
            assert result.rank <= len(u.marks) * len(v.marks) + 1
            assert all(result.accepts(w) for w in samples[u])
            assert not any(result.accepts(w) for w in samples[v])
            sentences += 1
    print("product pairs", pairs + sentences, "aligned", pairs, "separated", sentences)


def next_state(state, b):
    """Advance a deterministic reader for the three-predicate first-error rule."""
    a, status = state
    if status == "top" or b == 7:
        return None, "top"
    if status == "empty" or b == 0:
        return None, "empty"
    if status == "defect":
        return None, status
    index = {1: 0, 2: 1, 4: 2, 3: 0, 6: 1, 5: 2}
    error = (index[b] - index[a]) % 3 - 1
    if error:
        edge = a.bit_count(), b.bit_count()
        if edge == (2, 2):
            return None, "defect"
        if (edge, error) not in {((1, 2), -1), ((2, 1), 1)}:
            status = "illegal"
        elif status == 0:
            status = error
    return b, status


def check_monotonicity():
    """Test all lengths by finite reachability on this particular pair of DFAs."""
    start = (5, 0)  # D_2, no error
    steps = [(a, b) for a, b in product(range(8), repeat=2) if below(a, b)]
    seen = {(start, start)}
    queue = deque(seen)

    def accept(state):
        return next_state(state, 5)[1] in {"top", "defect", -1}

    while queue:
        lower, upper = queue.popleft()
        assert not accept(lower) or accept(upper)
        for a, b in steps:
            target = next_state(lower, a), next_state(upper, b)
            if target not in seen:
                seen.add(target)
                queue.append(target)
    print("reachable pairs of reader states", len(seen))


def allowed_intervals(rows):
    """Column interval for each row after challenging all other rows.

    Each earlier row must have some earlier column, and each later row
    some later column. Calculate both constraints from the old relation.
    """
    lo, hi = [0] * len(rows), [len(rows[0])] * len(rows)
    for i in range(1, len(rows)):
        lo[i] = max(lo[i - 1], rows[i - 1].index(1) + 1)
    for i in range(len(rows) - 2, -1, -1):
        hi[i] = min(hi[i + 1], rows[i + 1].rindex(1))
    return list(zip(lo, hi))


def first_separating_rank(u, v):
    """Full positive two-variable order game for two given nonempty words."""
    rows = [bytearray(below(a, b) for b in v) for a in u]
    for rank in range(1, len(u) * len(v) + 2):
        cols = list(map(bytearray, zip(*rows)))
        if not all(map(any, rows)) or not all(map(any, cols)):
            return rank
        x_bounds = allowed_intervals(rows)
        y_bounds = allowed_intervals(cols)
        changed = False
        for i, (left, right) in enumerate(x_bounds):
            for j, (bottom, top) in enumerate(y_bounds):
                if rows[i][j] and not (left <= j < right and bottom <= i < top):
                    rows[i][j] = 0
                    changed = True
        if not changed:
            return None
    raise AssertionError("The relation must stabilize or lose totality")


@cache
def word(q, s):
    """Use the natural bit-mask order, which extends inclusion."""
    if q == 1:
        return ()
    return tuple(c for i in range(s) for c in (i, *word(q - 1, i + 1)))


def rank_examples():
    for s, q in ((2, 2), (2, 4), (2, 8), (2, 12), (4, 5), (4, 6), (8, 3), (8, 4)):
        u = word(q, s)
        assert len(u) == comb(q + s - 1, s) - 1
        assert u.count(0) == comb(q + s - 2, s)
        v = u + (s - 1,) * len(u)
        first = first_separating_rank(u, v)
        assert first is not None and first > (u.count(0) + 1) // 2
        print(f"s={s} q={q} length={len(u)} empty={u.count(0)} first={first}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization")
    check_monotonicity()
    rank_examples()
    product_cases()
