"""Construct a comparable pair or a positive two-variable separator.

One nonnegative integer is a predicate bit set. Gaps are sets of allowed
letters, with zero repetitions always possible. See ../manuscripts/order.md.
"""

from collections import deque
from dataclasses import dataclass
from typing import Literal


def below(a: int, b: int) -> bool:
    return a & b == a


@dataclass(frozen=True)
class Product:
    marks: tuple[int, ...]
    gaps: tuple[frozenset[int], ...]

    def __post_init__(self):
        if len(self.gaps) != len(self.marks) + 1:
            raise ValueError("Need one more gap than marks")
        for c in (*self.marks, *(a for gap in self.gaps for a in gap)):
            if type(c) is not int or c < 0:
                raise ValueError("Each letter must be a nonnegative integer")

    def accepts(self, word):
        """Independent nondeterministic parse, allowing arbitrary gap lengths."""
        states = {0}
        for c in word:
            gap_steps = {i for i in states if c in self.gaps[i]}
            marks = {i + 1 for i in states if i < len(self.marks) and self.marks[i] == c}
            states = gap_steps | marks
        return len(self.marks) in states


@dataclass(frozen=True)
class Pair:
    lower: tuple[int, ...]
    upper: tuple[int, ...]


@dataclass(frozen=True)
class Step:
    kind: Literal["exists", "forall"]
    letter: int
    # For nonterminal steps include x itself in the quantified region?
    inclusive: bool = False


@dataclass(frozen=True)
class Separator:
    initial: bool
    steps: tuple[Step, ...]  # innermost first, terminal step last

    @property
    def rank(self):
        return len(self.steps)

    def accepts(self, word):
        """Evaluate the formula directly by taking prefix or suffix folds."""
        values = [self.initial] * len(word)
        for k, step in enumerate(self.steps):
            exists = step.kind == "exists"
            acc = not exists
            indices = range(len(word)) if exists else reversed(range(len(word)))
            for i in indices:
                prev = acc
                if exists:
                    acc = acc or (values[i] and below(step.letter, word[i]))
                else:
                    acc = acc and (values[i] or not below(word[i], step.letter))
                values[i] = acc if step.inclusive else prev
            if k + 1 == self.rank:
                return acc  # At the terminal vertex the whole word is quantified.
        raise ValueError("A sentence needs a terminal step")

    def formula(self, predicates: int) -> str:
        """Display the order-only sentence on a fixed alphabet of bit sets."""
        if predicates < 0 or any(t.letter.bit_length() > predicates for t in self.steps):
            raise ValueError("Alphabet too small for this separator")
        x, y = "x", "y"
        theta = f"{x} ≤ {x}" if self.initial else f"{x} < {x}"
        for k, step in enumerate(self.steps):
            exists = step.kind == "exists"
            sign, join = ("∃", " ∧ ") if exists else ("∀", " ∨ ")
            bits = [f"P{i}({x})" for i in range(predicates)
                    if bool(step.letter & (1 << i)) == exists]
            # Omitting the empty conjunction/disjunction has the right identity.
            clauses = [theta, *bits]
            if k + 1 < self.rank:
                cmp = "≤" if exists == step.inclusive else "<"
                clauses.insert(0, f"{x} {cmp} {y}")
            theta = f"{sign}{x} ({join.join(clauses)})"
            x, y = y, x
        return theta


def separate(lower: Product, upper: Product) -> Pair | Separator:
    """Use the shortest table path, or reconstruct the unreachable frontier."""
    a, b = (None, *lower.marks), (None, *upper.marks)
    m, n = len(lower.marks), len(upper.marks)
    # Entries store usable letters, keeping 0 distinct from an impossible match.
    upper_gap = {(i, j): min((c for c in gap if below(a[i], c)), default=None)
                 for i in range(1, m + 1) for j, gap in enumerate(upper.gaps)}
    lower_gap = {(i, j): min((c for c in gap if below(c, b[j])), default=None)
                 for i, gap in enumerate(lower.gaps) for j in range(1, n + 1)}

    def moves(i, j):
        if i <= m:
            yield (i + 1, j), None
        if j > 0:
            yield (i, j - 1), None
        if i <= m and upper_gap[i, j] is None:
            if j == n:
                yield None, Step("exists", a[i])
            else:
                yield (i + 1, j + 1), Step("exists", a[i])
                if not below(a[i], b[j + 1]):
                    yield (i, j + 1), Step("exists", a[i], True)
        if j > 0 and lower_gap[i - 1, j] is None:
            if i == 1:
                yield None, Step("forall", b[j])
            else:
                yield (i - 1, j - 1), Step("forall", b[j])
                if not below(a[i - 1], b[j]):
                    yield (i - 1, j), Step("forall", b[j], True)

    queue = deque((i, 0) for i in range(1, m + 2))
    queue.extend((m + 1, j) for j in range(1, n + 1))
    parent = dict.fromkeys(queue)
    while queue:
        node = queue.popleft()
        for target, step in moves(*node):
            if target is None:
                steps = [step]
                while parent[node] is not None:
                    node, step = parent[node]
                    if step is not None:
                        steps.append(step)
                return Separator(node[1] == 0, tuple(reversed(steps)))
            if target not in parent:
                parent[target] = node, step
                queue.append(target)

    frontier = [0] * (m + 2)
    for i, j in parent:
        frontier[i] = max(frontier[i], j)
    events = [(lower_gap[0, j], b[j]) for j in range(1, frontier[1] + 1)]
    for i in range(1, m + 1):
        j, stop = frontier[i], frontier[i + 1]
        if j < stop and below(a[i], b[j + 1]):
            j += 1
            events.append((a[i], b[j]))
        else:
            events.append((a[i], upper_gap[i, j]))
        events.extend((lower_gap[i, k], b[k]) for k in range(j + 1, stop + 1))
    return Pair(tuple(x for x, _ in events), tuple(y for _, y in events))
