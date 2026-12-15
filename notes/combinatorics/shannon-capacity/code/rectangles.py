"""Expand the terminal rows, mark successive sides and check separation."""

from collections import Counter
from functools import cache
from itertools import product
from math import isqrt, prod
from typing import NamedTuple

from layout import FIXED, FLIP, WIDTHS, assemble, node_test, side
from physical import conflict_index, require, separated_rows


class Piece(NamedTuple):
    """A product inside a token, with a possible mark on its first factor."""

    token: tuple
    factors: tuple
    marked: int = 0


def coefficients(seed, sides, layout, count, subcodes):
    nodes = assemble(layout["nodes"], seed, sides, count)
    compare = node_test(nodes)

    @cache
    def layers(i, a):
        """Each layer has three lists of products for N, D and X or their mirrors."""
        node = nodes[i]
        if not node.frame:
            even = (((i, "N"),),)
            odd = (((i, a),),)
            return ((even, odd, even + odd),)
        if node.frame[0] == "f":
            return layers(node.source[0], FLIP[a])

        l, r = node.frame
        s, h, v = node.source
        first, second = (h, v) if a == "D" else (v, h)

        def cut(kind, mode, letter):
            if kind == "Q" and mode == "zero":
                return ()
            return (((l, kind, mode), (r, letter)),)

        out = [tuple(tuple(p + ((r, "N"),) for p in part) for part in layer)
               for layer in layers(s, a)]
        x, y, z = out[0]
        extra = cut("Q", first, a)
        out[0] = x + extra, y, z + extra
        out.append((cut("Q", second, FLIP[a]), cut("P", second, FLIP[a]),
                    cut("P", "zero", FLIP[a])))
        return tuple(out)

    @cache
    def mass(factors, marked=False):
        value = 1
        for unit in factors:
            if len(unit) == 2:
                i, a = unit
                value *= count.free(WIDTHS[-1 - i]) if i < 0 else nodes[i].weights[a]
            elif not marked:
                l, kind, mode = unit
                value *= side(nodes[l], mode, sides, count)[kind == "Q"]
        return value

    @cache
    def parts(j, token):
        i, a = token
        if i == -1:
            require(a == "B", "invalid free slot")
            return (Piece(token, ((-1 - j, "B"),)),)
        require(0 <= i < len(nodes) and nodes[i].width == WIDTHS[j] and a in FLIP,
                "invalid token")
        if a in FIXED:
            return (Piece(token, (token,)),)
        letter = "A" if a in "AY" else "D"
        col = 0 if a == "N" else 1 if a in "AD" else 2
        out = tuple(Piece(token, p) for layer in layers(i, letter) for p in layer[col])
        require(sum(mass(x.factors) for x in out) == nodes[i].weights[a], "token mass")
        return out

    def expand(cell):
        for triple in cell:
            require(len(triple) == 3, "wrong number of slots")
            for j, t in enumerate(triple):
                parts(j, t)
        if len(cell) == 1:
            yield from product(*(parts(j, t) for j, t in enumerate(cell[0])))
            return

        u, v = cell
        j = 0 if u[0][1] == "X" else 1
        require(u[1 - j] == v[1 - j] and u[j][1] == v[2][1] == "X"
                and u[2][1] == v[j][1] == "D", "cell shape")
        require(u[j][0] == v[j][0] and u[2][0] == v[2][0], "layer nodes differ")
        for a, b in product(layers(u[j][0], "D"), layers(v[2][0], "D")):
            x, y, z = (sum(map(mass, group)) for group in a)
            w, c, d = (sum(map(mass, group)) for group in b)
            # Make this choice once, using the original masses before marking.
            plan = ((2, 1), (1, 0)) if z * c + y * w >= x * c + y * d else ((0, 1), (1, 2))
            for left, right in plan:
                for fixed, p, q in product(parts(1 - j, u[1 - j]), a[left], b[right]):
                    row = [fixed, fixed, None]
                    row[j] = Piece((u[j][0], "NDX"[left]), p)
                    row[2] = Piece((u[2][0], "NDX"[right]), q)
                    yield tuple(row)

    def apply_marks(rows, runs):
        indices = (marks for *marks, n in runs for _ in range(n))
        for row, marks in zip(rows, indices, strict=True):
            require(len(set(marks)) == len(marks) <= 2, "invalid list of slots")
            for level, a in enumerate(marks, 1):
                require(a in (1, 2, 3), "invalid slot to mark")
                p = row[a - 1]
                l, kind, mode = p.factors[0]
                require(mode in ("flat", "own") and 5 <= nodes[l].width <= 45
                        and nodes[l].ordinary, "invalid marked side")
                row = row[:a - 1] + (p._replace(marked=level),) + row[a:]
            yield row

    def tags(row):
        result = [None] * sum(bool(x.marked) for x in row)
        for j, x in enumerate(row):
            if x.marked:
                i, a, _ = x.factors[0]
                result[x.marked - 1] = j, nodes[i].width // 5, a
        return result

    def conditional(x, y):
        # The first differing marks must be aligned with opposite roles.
        for p, q in zip(x, y):
            if p == q:
                continue
            return p[:2] == q[:2]
        return False

    @cache
    def separated(x, y):
        i, a = x.token
        j, b = y.token
        if min(i, j) < 0:
            return False
        if not (x.marked or y.marked) or a in FIXED or b in FIXED:
            if compare(i, a, j, b):
                return True
        # Only compare aligned factors of the same width, starting at the right.
        for p, q in zip(reversed(x.factors), reversed(y.factors)):
            if nodes[p[0]].width != nodes[q[0]].width:
                break
            if len(p) == len(q) == 2 and compare(*p, *q):
                return True
            if len(p) == len(q) == 3 and p[0] == q[0] and p[1] != q[1]:
                e = "marked" if x.marked else p[2]
                f = "marked" if y.marked else q[2]
                if p[1] == "P":
                    e, f = f, e
                return e == f != "marked" or f == "own"
        return False

    cells = [tuple(tuple(map(tuple, triple)) for triple in cell) for cell in layout["cells"]]
    original = [list(expand(cell)) for cell in cells]
    marked = [list(apply_marks(rows, runs))
              for rows, runs in zip(original, layout["marks"], strict=True)]
    blocks = layout["blocks"]

    def check_blocks(rows):
        words, ids = [], []
        sizes = [Counter() for _ in blocks]
        for b, block in enumerate(blocks):
            require(block and all(0 <= i < len(rows) for i in block), "invalid block")
            for i in block:
                for row in rows[i]:
                    ids.append(b)
                    words.append(row)
                    key = tuple(t[1:] for t in tags(row))
                    sizes[b][key] += prod(mass(x.factors, x.marked) for x in row)
        matches = conflict_index(words, separated)
        masks = [sum(1 << i for i, b in enumerate(ids) if b == j) for j in range(len(blocks))]
        labels = list(map(tags, words))
        edges = [[i != j for j in range(len(blocks))] for i in range(len(blocks))]
        for i, row in enumerate(words):
            bits = matches(row) & ((1 << i) - 1)
            a = ids[i]
            for b, mask in enumerate(masks):
                if a != b and not edges[a][b]:
                    continue
                clash = bits & mask
                while clash:
                    j = clash.bit_length() - 1
                    if not conditional(labels[i], labels[j]):
                        require(a != b, "conflict within block")
                        edges[a][b] = edges[b][a] = False
                        break
                    clash ^= 1 << j
        return sizes, edges

    left, left_edges = check_blocks(marked)
    right, right_edges = check_blocks(original)
    pairs = layout["rows"]
    require(all(len(row) == 2 and all(0 <= i < len(blocks) for i in row)
                for row in pairs), "terminal shape")
    edges = (left_edges, right_edges)
    tagged = [tuple(enumerate(row)) for row in pairs]
    separated_rows(tagged, lambda x, y: edges[x[0]][x[1]][y[1]])
    # Every term in (7) must also separate when both blocks are marked.
    separated_rows(tagged, lambda x, y: left_edges[x[1]][y[1]])
    grouped = Counter()
    for i, j in pairs:
        for tag, value in left[i].items():
            grouped[tag] += value * right[j][()]

    # Sum the unmarked and singly marked rows directly. For two marks
    # group by the first type and the second width, then take the
    # fourth root of the weight for four positions with those tags.
    result = Counter()
    for key, value in grouped.items():
        if len(key) < 2:
            result[key[0] if key else None] += value
    pairs = {(key[0], key[1][0]) for key in grouped if len(key) == 2}
    for s, k in pairs:
        p, q = (grouped[s, (k, a)] for a in "PQ")
        value = sum(w * p**(4 - i.bit_count()) * q**i.bit_count()
                    for i, w in enumerate(subcodes[k]))
        require(value > 0, "empty secondary family")
        result[s] += isqrt(isqrt(value))
    require(result[None] > 0 and all(result[k, a] > 0 for k in range(1, 10) for a in "PQ"),
            "missing coefficient")
    return result, left
