"""Rational checks for filling marks in both blocks of a target."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from math import isqrt, prod

from physical import require

WIDTHS = range(1, 10)
GRID = 10**45


def lower(x):
    return Fraction((x * GRID) // 1, GRID)


@dataclass(frozen=True)
class Mass:
    """A weight and the total weighted counts of each kind of anchor."""

    value: Fraction = Fraction(0)
    counts: tuple = (0,) * 9

    def __add__(self, other):
        return Mass(self.value + other.value,
                    tuple(a + b for a, b in zip(self.counts, other.counts, strict=True)))

    def __mul__(self, other):
        return Mass(self.value * other.value,
                    tuple(a * other.value + b * self.value
                          for a, b in zip(self.counts, other.counts, strict=True)))

    def quarter(self):
        """Divide mean consumption by four and round the fourth root down."""
        require(self.value > 0, "empty group of four")
        factor = Fraction(isqrt(isqrt((GRID**4 / self.value**3) // 1)), GRID)
        require(factor > 0, "empty fourth-root bound")
        return Mass(factor * self.value, tuple(factor * v / 4 for v in self.counts))


def lists(layout):
    return ({tuple(b) for _, *b in layout["left"]}
            | {tuple(b) for _, _, *b in layout["right"]}
            | {(k,) * 4 for k in WIDTHS})


def check(layout, tables, anchors, blocks, count):
    denominator = layout["denominator"]
    require(type(denominator) is int and denominator > 0, "denominator")

    def number(n):
        require(type(n) is int and n > 0, "positive numerator")
        return Fraction(n, denominator)

    def weight(n, length):
        return lower(Fraction(n, count.free(length)))

    gamma = dict(zip(WIDTHS, map(number, layout["prices"]), strict=True))
    c = {s: weight(v, 300 - (5 * s[0] if s else 0)) for s, v in anchors.items()}
    require(0 < c[None] < 1, "unmarked anchor coefficient")
    rows = {}
    for batch, bins in tables.items():
        rows[batch] = []
        for mask, n in enumerate(bins):
            types = tuple((k, "PQ"[mask >> i & 1]) for i, k in enumerate(batch))
            rows[batch].append((types, weight(n, 5 * sum(batch))))

    # D. One right mark uses the distinguished entry of the list.
    right = defaultdict(Mass)
    probabilities = Counter()
    for numerator, j, *batch in layout["right"]:
        require(type(j) is int and 0 <= j < len(batch), "distinguished entry")
        chance = number(numerator)
        probabilities[batch[j]] += chance
        other = batch[:j] + batch[j + 1:]
        for types, w in rows[tuple(batch)]:
            value = lower(chance * w * prod(c[t] / gamma[t[0]]
                                            for i, t in enumerate(types) if i != j))
            right[types[j]] += Mass(value, tuple(value * other.count(k) for k in WIDTHS))
    require(all(probabilities[k] == 1 for k in WIDTHS), "probability sums")

    # Compute each right block, then group target products by their left types.
    local = [{seq: weight(v, 150 - 5 * sum(k for k, _ in seq))
              for seq, v in row.items()} for row in blocks]
    totals = [sum((prod((right[t] for t in seq), start=Mass(w))
                   for seq, w in row.items()), Mass()) for row in local]
    grouped = defaultdict(Mass)
    for i, j in layout["rows"]:
        for seq, w in local[i].items():
            grouped[seq] += Mass(w) * totals[j]

    def fill(batch, lookup):
        return sum((prod((lookup(t) for t in types), start=Mass(w))
                    for types, w in rows[batch]), Mass())

    # E. Sum over second left marks using homogeneous lists.
    pairs = {(seq[0], seq[1][0]) for seq in grouped if len(seq) == 2}
    for s, k in pairs:
        group = fill((k,) * 4, lambda t: grouped[s, t])
        grouped[s,] += group.quarter()

    # F. Use the prescribed lists for first left marks.
    support = Counter()
    contributions = []
    for numerator, *batch in layout["left"]:
        beta = number(numerator)
        for k in batch:
            support[k] += beta
        group = fill(tuple(batch), lambda t: grouped[t,])
        contributions.append((beta, group, batch))
    z = 1 - sum(support.values())
    require(0 < z < grouped[()].value, "unmarked target surplus")
    require(all(support[k] > 0 for k in WIDTHS), "unused first width")
    for _, group, batch in contributions:
        require(group.value >= prod(support[k] for k in batch), "target batch inequality")

    # Mean demand per target and available anchors per target.
    contributions.append((z, grouped[()], []))
    demand = [sum(p * m.counts[k - 1] / m.value for p, m, _ in contributions)
              for k in WIDTHS]
    scale = sum(demand) / (1 - c[None])
    require(all(0 < demand[k - 1] <= scale * gamma[k] for k in WIDTHS), "anchor supply")
    return ((grouped[()].value - z) * GRID) // 1
