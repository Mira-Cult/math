"""Exact nonnegative combination for the twelve-vertex entropy argument.

C weight S x y uses a hexadecimal mask S and decimal vertex indices.
P weight v i j and T weight v i j k use decimal indices throughout.
Discovery used numerical LP. Verification uses only integer arithmetic.
"""

from collections import Counter
from itertools import combinations

FACES = ("021", "0542", "015", "123", "1345", "243")
VERTICES = frozenset(range(12))
EDGES = {frozenset((int(x), 6 + j)) for j, face in enumerate(FACES) for x in face}
NEIGHBORS = {x: {y for y in VERTICES if frozenset((x, y)) in EDGES} for x in VERTICES}
REVERSAL = (3, 2, 1, 0, 5, 4, 9, 10, 11, 6, 7, 8)
DUALITY = (8, 7, 10, 11, 9, 6, 5, 1, 0, 4, 2, 3)
SYMMETRIES = (
    tuple(range(12)),
    REVERSAL,
    DUALITY,
    tuple(REVERSAL[x] for x in DUALITY),
)

CERTIFICATE = """\
C 1470 000 0 4
C 2940 000 0 5
C 416 003 2 5
C 7101 003 2 8
C 4549 003 8 9
C 2284 003 8 10
C 1320 005 1 5
C 1802 005 1 11
C 38 005 3 5
C 192 005 5 6
C 4558 005 6 7
C 124 005 7 9
C 86 005 7 11
C 2351 006 0 3
C 427 006 6 9
C 2088 006 6 10
C 174 006 7 11
C 866 012 2 3
C 954 012 2 5
C 76 014 3 6
C 2353 014 3 7
C 2185 014 7 11
C 76 014 10 11
C 210 030 1 2
C 22839 007 3 6
C 2027 007 4 6
C 705 007 5 6
C 2719 007 6 8
C 557 007 6 10
C 2034 007 7 8
C 38 00b 5 9
C 2682 015 7 9
C 2148 015 7 10
C 1585 016 3 7
C 235 016 10 11
C 1820 01a 0 10
C 2049 01a 7 10
C 192 01a 9 10
C 3185 01a 10 11
C 7142 01c 0 11
C 350 01c 1 7
C 183 01c 7 11
C 1202 032 2 10
C 324 032 3 7
C 898 032 7 10
C 2079 045 1 11
C 2671 045 7 8
C 316 046 0 3
C 2151 046 0 10
C 48 046 3 8
C 427 046 8 9
C 38 04a 7 11
C 86 04a 9 10
C 4549 04c 0 11
C 76 054 3 7
C 26 085 1 4
C 1994 085 3 5
C 420 085 4 5
C 115 085 8 10
C 2079 085 8 11
C 134 085 9 10
C 316 086 0 9
C 114 086 4 6
C 1832 086 8 10
C 191 08c 0 4
C 1820 08c 4 9
C 38 08c 5 11
C 235 08c 9 11
C 216 094 0 1
C 4264 094 0 11
C 58 094 9 10
C 76 0a2 8 9
C 123 0c1 8 10
C 38 0c1 8 11
C 2174 103 2 5
C 96 106 0 4
C 78 106 0 10
C 1888 10a 0 2
C 16064 00f 6 7
C 4424 00f 6 10
C 2027 017 3 6
C 1782 01b 7 10
C 7142 01d 1 11
C 38 01d 10 11
C 38 01e 0 9
C 324 035 1 7
C 38 036 7 8
C 2313 047 3 5
C 38 04d 1 4
C 4463 04d 7 11
C 86 04d 10 11
C 316 04e 0 10
C 48 04e 7 8
C 2682 06a 9 10
C 2376 087 8 10
C 1994 08d 5 11
C 191 08d 6 11
C 557 08e 9 11
C 96 095 5 9
C 1706 096 0 3
C 209 096 10 11
C 38 09a 0 2
C 2011 09a 2 10
C 191 09c 0 10
C 235 0a6 4 6
C 1956 0aa 0 10
C 134 0aa 2 10
C 58 0aa 9 10
C 38 0ac 0 10
C 410 0b2 2 3
C 519 0b2 2 10
C 293 0b2 6 11
C 192 0c5 5 11
C 38 0c6 0 4
C 134 0c6 4 8
C 38 0ca 9 10
C 76 0d2 0 3
C 76 0d4 1 3
C 58 0e4 1 4
C 1888 10b 2 10
C 86 10e 7 9
C 96 116 0 10
C 3185 125 1 7
C 358 126 7 10
C 38 12a 7 9
C 2671 145 1 7
C 427 146 0 9
C 48 146 0 10
C 183 185 5 6
C 1832 186 0 5
C 235 1a4 0 9
C 1820 1a4 6 10
C 86 245 7 11
C 96 285 4 6
C 379 286 3 6
C 38 305 7 10
C 1993 30a 2 5
C 86 30a 7 10
C 153 485 1 3
C 1617 486 0 4
C 215 486 0 9
C 1993 50a 5 9
C 2065 01f 6 10
C 888 01f 9 10
C 6254 01f 10 11
C 324 037 7 10
C 1463 067 3 7
C 183 067 8 9
C 4740 08f 6 9
C 15748 08f 6 11
C 38 097 6 10
C 1426 097 10 11
C 1820 09b 9 10
C 1820 09e 0 9
C 1994 0ab 10 11
C 134 0ae 9 10
C 86 0ba 2 10
C 38 0c7 3 8
C 4654 0cd 9 11
C 48 0ce 10 11
C 134 0d6 8 10
C 76 0da 0 2
C 235 0e6 0 10
C 293 0f2 2 10
C 58 0f4 10 11
C 888 127 3 7
C 38 136 7 10
C 427 147 7 9
C 2174 187 5 6
C 86 18e 6 9
C 183 1a5 6 10
C 1955 1a6 0 3
C 38 1aa 0 10
C 32 1c6 0 10
C 293 1c6 5 9
C 2682 255 1 7
C 86 28b 6 10
C 48 28e 6 11
C 96 295 5 11
C 96 295 6 11
C 58 2aa 6 10
C 235 2ac 6 11
C 96 2c5 1 5
C 273 2ca 2 5
C 58 2ca 2 8
C 1993 32a 2 10
C 38 32a 6 7
C 86 34a 7 10
C 38 386 5 6
C 86 38a 0 10
C 230 487 3 8
C 153 487 4 5
C 2146 487 8 9
C 153 48b 4 5
C 1826 496 3 5
C 215 496 8 11
C 10 49a 6 11
C 567 4c5 1 11
C 230 507 3 6
C 134 507 4 6
C 1994 50b 2 4
C 76 09f 6 10
C 2796 0af 4 8
C 4346 0af 8 10
C 2065 0af 9 10
C 2351 0cf 5 9
C 2111 0cf 10 11
C 1698 0e7 8 9
C 183 167 7 10
C 1955 1ae 0 10
C 38 1ce 0 5
C 293 1e6 0 9
C 2682 257 7 8
C 183 25e 8 11
C 1820 29b 2 10
C 134 2ae 10 11
C 96 2c7 8 10
C 86 2cb 2 10
C 4654 2cd 1 11
C 58 2d5 10 11
C 58 2d6 0 11
C 96 2e5 1 11
C 293 2e6 0 10
C 38 2ea 2 8
C 235 2ec 1 11
C 38 36a 2 10
C 38 3a6 6 10
C 331 3c6 0 11
C 144 3ca 2 10
C 77 48f 6 9
C 153 49b 5 9
C 86 4b5 1 11
C 1307 4b6 0 3
C 215 4c7 8 9
C 86 4cd 4 5
C 2194 4ce 9 11
C 134 4d6 3 8
C 10 4da 5 11
C 235 4e6 0 11
C 15854 50f 4 9
C 230 50f 6 7
C 1994 51d 1 7
C 215 52e 4 9
C 38 52e 7 11
C 1740 52e 9 11
C 48 595 3 5
C 38 5aa 0 9
C 2796 0bf 8 10
C 38 1ee 0 9
C 2351 2cf 5 11
C 1991 2e7 8 11
C 2682 357 7 10
C 183 35e 10 11
C 38 36e 0 10
C 369 49f 6 11
C 6118 49f 8 11
C 38 4b7 6 8
C 273 4b7 8 9
C 331 4bb 2 8
C 1820 4cf 4 5
C 67 4cf 4 8
C 163 4cf 5 9
C 86 4dd 1 11
C 134 4de 8 11
C 239 4ed 4 9
C 235 4ee 8 9
C 58 4f5 8 11
C 10 4fa 8 9
C 15854 51f 7 9
C 273 53e 7 9
C 48 59d 1 5
C 20 5a7 4 6
C 163 5a7 6 11
C 2174 5b6 0 3
C 20 5b6 3 6
C 273 5b6 6 9
C 86 5ba 6 11
C 2217 70f 6 7
C 1692 78b 4 5
C 38 36f 7 10
C 1820 4bf 6 9
C 201 4df 8 11
C 163 4ef 8 9
C 273 4fe 9 11
C 5349 59f 5 9
C 5864 59f 5 11
C 8813 59f 9 11
C 186 5af 9 11
C 2217 5be 0 11
C 20 5be 6 9
C 58 5f5 1 11
C 2174 5fa 0 11
C 508 6d7 8 11
C 239 6db 5 11
C 10 6f5 8 11
C 263 757 3 5
C 2174 757 7 11
C 68 78f 5 11
C 1692 79b 2 5
C 1820 4ff 9 11
C 8081 5bf 9 11
C 273 777 3 7
C 2174 7bd 1 11
C 20 7be 6 11
C 239 7ed 1 4
C 8813 d9f 6 9
C 2352 7bf 6 11
C 8358 ddf 5 9
P 700 0 6 7
P 3920 0 7 8
T 1610 0 6 7 8
T 1610 1 6 8 10
T 350 1 6 9 10
T 1610 1 8 9 10
T 5180 4 7 10 11
"""


def image(perm, subset):
    return frozenset(perm[i] for i in subset)


def require(condition):
    if not condition:
        raise ValueError("invalid certificate or coefficient identity")


def row(kind, fields):
    """Return a valid list of (coefficient, subset) pairs, before averaging."""
    if kind == "C":
        mask, first, second = fields
        code = int(mask, 16)
        require(0 <= code < (1 << 12))
        base = {i for i in VERTICES if code >> i & 1}
        a, b = int(first), int(second)
        require({a, b} <= VERTICES - base and a != b and {a, b} not in EDGES)
        return [(1, base | {a, b}), (1, base), (-1, base | {a}), (-1, base | {b})]
    vertex, *others = map(int, fields)
    leaves = set(others)
    require(leaves <= NEIGHBORS[vertex])
    if kind == "P":
        require(len(others) == len(leaves) == 2)
        return [(3, leaves | {vertex}), (-2, leaves)]
    require(kind == "T" and len(others) == len(leaves) == 3)
    return [(6, leaves | {vertex}), (-3, leaves)] + [
        (-1, pair) for pair in combinations(leaves, 2)
    ]


def main():
    for perm in SYMMETRIES:
        require(set(perm) == VERTICES)
        require({image(perm, e) for e in EDGES} == EDGES)

    total = Counter()
    counts = Counter()
    triple_weight = 0
    for line in CERTIFICATE.splitlines():
        kind, weight, *fields = line.split()
        w = int(weight)
        require(w > 0)
        counts[kind] += 1
        if kind == "T":
            triple_weight += w
        for coeff, subset in row(kind, fields):
            for perm in SYMMETRIES:
                total[image(perm, subset)] += w * coeff

    expected = Counter({VERTICES: 10710 * len(SYMMETRIES)})
    for v in VERTICES:
        for pair in combinations(NEIGHBORS[v], 2):
            expected[frozenset(pair)] -= 35 * len(SYMMETRIES)

    for mask in range(1 << 12):
        subset = frozenset(i for i in VERTICES if mask >> i & 1)
        if len(subset) >= 2:  # The empty set and singleton values vanish.
            require(total[subset] == expected[subset])
    require(counts == {"C": 308, "P": 2, "T": 5} and triple_weight == 10360)
    require(35 * 10000 > 6 * triple_weight)
    print("308 C, 2 P, 5 T. Triple weight 10360. Identity 10710 F(V) - 35 B.")


if __name__ == "__main__":
    main()
