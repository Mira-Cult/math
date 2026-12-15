"""Realize the seven labels recursively, then test terminal rectangles."""

from dataclasses import dataclass
from functools import cache
from itertools import product
from math import prod

from physical import EDGES, LABELS, require, separated_rows

FLIP = dict(zip(LABELS + "XY", "BNDAOVHYX"))
FIXED = {"B": "BB HD VA DV AH", "O": "ON NO", "H": "HN NV", "V": "VN NH"}
WIDTHS = (35, 65, 50)
REFERENCE = (40, 80, 55, 40, 80, 55, 175, 40, 80, 55)


@dataclass
class Node:
    width: int
    weights: dict
    frame: tuple
    ordinary: bool
    source: tuple


def side(left, mode, sides, count):
    if mode == "zero":
        return count.free(left.width), 0
    if mode == "own":
        x = left.weights
        return x["N"], x["A"] + x["D"]
    require(mode == "flat" and left.ordinary, "side code requires ordinary left")
    return sides[left.width // 5]


def assemble(instructions, seed, sides, count):
    nodes = []
    for op, *args in instructions:
        if op == "b":
            weights = dict(seed, X=seed["N"] + seed["D"], Y=seed["N"] + seed["A"])
            nodes.append(Node(5, weights, (), True, ()))
            continue
        if op == "f":
            i, = args
            require(0 <= i < len(nodes), "flip source")
            u = nodes[i]
            weights = {a: u.weights[FLIP[a]] for a in FLIP}
            nodes.append(Node(u.width, weights, ("f", u.frame), u.ordinary, (i,)))
            continue
        require(op in ("p", "h"), "unknown instruction")
        l, r, *options = args
        s, h, v = (l, "own", "own") if op == "p" else options
        require(all(0 <= i < len(nodes) for i in (l, r, s)), "product source")
        left, right, source = nodes[l], nodes[r], nodes[s]
        require(source.frame == left.frame and source.width == left.width, "source frame")
        x, y, z = left.weights, right.weights, source.weights

        ph, qh = side(left, h, sides, count)
        pv, qv = side(left, v, sides, count)
        w = {a: sum(x[i] * y[j] for i, j in words.split()) for a, words in FIXED.items()}
        w["N"] = z["N"] * y["N"] + qh * y["D"] + qv * y["A"]
        w["A"] = z["A"] * y["N"] + ph * y["D"]
        w["D"] = z["D"] * y["N"] + pv * y["A"]
        w["X"] = z["X"] * y["N"] + qh * y["D"] + count.free(left.width) * y["A"]
        w["Y"] = z["Y"] * y["N"] + count.free(left.width) * y["D"] + qv * y["A"]
        ordinary = op == "p" and left.ordinary and right.ordinary
        nodes.append(Node(left.width + right.width, w, (l, r), ordinary, (s, h, v)))
    return nodes


def node_test(nodes):
    order = {"zero": 0, "flat": 1, "own": 2}

    @cache
    def separated(i, a, j, b):
        extended = {"X": "AV", "Y": "DH"}
        if a in extended:
            return b in extended[a] and separated(i, "N", j, b)
        if b in extended:
            return a in extended[b] and separated(i, a, j, "N")
        u, v = nodes[i], nodes[j]
        if a + b not in EDGES or u.frame != v.frame:
            return False
        if i == j or a in FIXED or b in FIXED:
            return True
        if u.frame[0] == "f":
            return separated(u.source[0], FLIP[a], v.source[0], FLIP[b])
        if b == "N":
            return separated(j, b, i, a)
        s, h, k = u.source
        t, g, m = v.source
        if a == "N" and (order[h] > order[g] if b == "A" else order[k] > order[m]):
            return False
        return separated(s, a, t, b)

    return separated


def reference_size(data, seed, sides, count):
    """Verify the original ten-slot layout and return its exact integer size."""
    layout = data["rectangles"]
    nodes = assemble(layout["nodes"], seed, sides, count)
    simple = {i: ns[0] for i, ns in enumerate(layout["representations"]) if len(ns) == 1}
    widths = {i: nodes[j].width for i, j in simple.items()}
    weights = {i: nodes[j].weights for i, j in simple.items()}
    compare = node_test(nodes)

    @cache
    def separated(x, y):
        i, a = x
        j, b = y
        if i == 3 or j == 3:
            return i == j and a + b in EDGES
        return compare(simple[i], a, simple[j], b)

    def mass(row):
        return prod(weights[i][a] for i, a in row)

    rule = data["rules"]["S3b"]
    triples = {a: [tuple(enumerate(w)) for w in rule[a]] for a in LABELS}
    require(tuple(widths[i] for i in range(3)) == REFERENCE[:3], "reference triple")
    for words in triples.values():
        separated_rows(words, separated)
    for a, b in EDGES:
        for u, v in product(triples[a], triples[b]):
            require(any(separated(x, y) for x, y in zip(u, v, strict=True)), "ternary edge")
    widths[3] = 175
    weights[3] = {a: sum(map(mass, words)) for a, words in triples.items()}
    tokens = list(map(tuple, layout["tokens"]))
    rows = []
    for p in layout["parents"]:
        for j in layout["templates"][p[7]]:
            row = tuple(tokens[i] for i in p[:7] + layout["tail_triples"][j])
            require(tuple(widths[i] for i, a in row) == REFERENCE, "reference widths")
            rows.append(row)
    separated_rows(rows, separated)
    return sum(map(mass, rows))
