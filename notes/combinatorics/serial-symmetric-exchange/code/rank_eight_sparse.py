"""Two-row circuit lift, Python 3.11+. Uses rank_seven_lift.py."""
from collections import defaultdict
from itertools import combinations

from rank_seven_lift import bit, bits, classes, matroids, triples

F, X, C = 3, 12, 240
A = F | C
rows = F | X


def pairs(s):
    return [a | b for a, b in combinations(bits(s), 2)]


def two_mats():
    for groups in classes(C, (1, 2)):
        yield frozenset(i | j for h, k in combinations(groups, 2)
                        for i in bits(h) for j in bits(k))


def restrictions():
    # Representatives of rank-two duals with basis F and spanning C,
    # up to permutations preserving F and C.
    result = {}
    for groups in classes(C, (1, 2)):
        if sum(bool(g & C) for g in groups) < 2:
            continue
        key = tuple(sorted((bool(g & F), g.bit_count()) for g in groups))
        result[key] = frozenset(i | j for h, k in combinations(groups, 2)
                                for i in bits(h) for j in bits(k))
    return result.values()


def extensions():
    # First two labels F, third the added point, last four C.
    out = defaultdict(set)
    for m in matroids():
        g = set()
        n = set()
        for t in triples:
            if bit[t] & m:
                s = (t & F) | ((t & 120) << 1)
                if t & 4:
                    g.add(s)
                else:
                    n.add(A ^ s)
        out[frozenset(g)].add(frozenset(n))
    return out


def cocircuits(t):
    return {sum(j for j in bits(A ^ i) if i | j in t) for i in bits(A)} - {0}


def circuits(n):
    return {sum(j for j in bits(A ^ h) if A ^ h ^ j in n)
            for h in pairs(A)} - {0}


def orthogonal(left, right):
    return all((x & y).bit_count() != 1 for x in left for y in right)


def possibilities(g, ext):
    h = {A ^ p for p in g}
    lines = cocircuits(g)
    candidates = {n: circuits(n) for n in ext}
    for t in two_mats():
        flats = cocircuits(t)
        if not orthogonal(lines, flats):
            continue
        visible = sum(b for b in bits(C) if any(F ^ a ^ b in t & g for a in bits(F)))
        required = [j for j in pairs(C) if C ^ j in t & g and (C ^ j) & visible]
        if not required:
            continue
        # A legal first F-pair leaves a nonserial last X-pair.
        # The two specified supports must be opposite singleton columns.
        allowed = defaultdict(list)
        for n, cir in candidates.items():
            mask = sum(b for b in bits(C) if C ^ b in n)
            if all((mask & j).bit_count() == 1 for j in required) and orthogonal(flats, cir):
                allowed[mask].append(n)
        for a, xs in allowed.items():
            for b, ys in allowed.items():
                if any((a ^ b) & j != j for j in required):
                    continue
                for x in xs:
                    for y in ys:
                        yield h | {X | p for p in t} | {4 | q for q in x} | {8 | q for q in y}


def start(p, q, r, s):
    return any(rows ^ i ^ b in p and C ^ i ^ b in q
               for i in bits(r) for b in bits(s))


def cut_possible(p, q):
    return any(X | g in p and F | (C ^ g) in q
               and any(rows ^ i ^ b in p and F | (C ^ g ^ b) | i in q
                       for i in bits(X) for b in bits(C ^ g))
               for g in pairs(C))


def serial(p, q):
    return any(rows ^ r ^ s in p and C ^ r ^ s in q
               and start(p, q, r, s) and start(q, p, rows ^ r, C ^ s)
               for r in pairs(rows) for s in pairs(C))


def run():
    extensions_by_type = extensions()
    count = total = tests = failures = 0
    for g in restrictions():
        ext = extensions_by_type[g]
        possible = list(possibilities(g, ext))
        bad = 0
        for p in possible:
            for q in possible:
                if not serial(p, q):
                    bad += 1
                    if cut_possible(p, q):
                        raise ValueError("A potential obstruction survived")
        count += 1
        total += len(possible)
        tests += len(possible)**2
        failures += bad
    print("restriction types, candidates, pairs, without a path", count, total, tests, failures)


if __name__ == '__main__':
    run()
