"""Physical frames for joint batches of widths 1 through 9."""

from physical import require, separated_rows

LETTERS = "BNADHVZWFXY"
FLIP = "BNDAVHWZFYX"
INDICES = (0, 1, 2, 3, 5, 6, 7, 1, 7)
EDGES = {uv for pair in "BH BV NA ND NH NV AD AH DV ZA ZD ZH WA WD WV FA FD XA XV YD YH".split()
         for uv in (pair, pair[::-1])}
RULE = {
    "B": "BB HD VA DV AH", "A": "AF FD", "D": "DF FA",
    "H": "HW WV", "V": "VZ ZH",
    "N": "NN AA AD DA DD", "Z": "ZW AA AD DA DD",
    "W": "WZ AA AD DA DD", "F": "FF AA AD DA DD",
    "X": "XZ AD DD *A", "Y": "YW AA DA *D",
}
WORDS = {
    2: "BB HD VA DV AH HN NV".split(),
    3: "AHB AZH BAV BBB BDH HXX VAX VBA VHV XHA XVX XZV".split(),
    4: """
    AHBB AVVA AXBH AXHX BABH BAHX BBBB BBHA DVBB DVHA HAAV HADH HVVX HXDB HXNX
    NVAB NVNA VADB VANX VBAB VBZA VVNV VXHV XXDH XXVX XXYV ZHDB ZHNX ZVVV
    """.split(),
}


def verify(table):
    def check(rows, n):
        require(all(len(w) == n for w in rows), "frame word width")
        separated_rows(rows, lambda x, y: x + y in EDGES)

    idx = {a: [i] for a, i in zip(LETTERS[:-2], INDICES, strict=True)}
    idx.update(X=idx["W"] + idx["D"], Y=idx["Z"] + idx["A"])
    for seq in idx.values():
        separated_rows([(i,) for i in seq], lambda i, j: table[i][j])
    flip = dict(zip(LETTERS, FLIP, strict=True))
    for a, b in EDGES:
        require(all(table[i][j] for i in idx[a] for j in idx[b]), "base physical edge")
        require(flip[a] + flip[b] in EDGES, "flip edge")
    for rows in RULE.values():
        check(rows.split(), 2)
    for a, b in EDGES:
        check(RULE[a].split() + RULE[b].split(), 2)
    for n, rows in WORDS.items():
        check(rows, n)


def batch_weights(base_data, count, batches):
    table, profiles = base_data
    verify(table)

    def frame(i):
        total, nonempty, singleton, signed = profiles[i]
        require(total == nonempty, "empty base parity mark")
        return tuple(count.count(a, 5) for a in (total, singleton, signed))

    def join(left, right):
        k, l = left[0], right[0]
        left = {**left[1], "*": (count.free(5 * k), 0, 0)}
        result = {
            a: tuple(sum(left[x][j] * right[1][y][j] for x, y in rows.split())
                     for j in range(3))
            for a, rows in RULE.items()
        }
        return k + l, result

    base = dict(zip(LETTERS[:-2], map(frame, INDICES), strict=True))
    base["X"] = tuple(x + y for x, y in zip(base["W"], base["D"], strict=True))
    base["Y"] = tuple(x + y for x, y in zip(base["Z"], base["A"], strict=True))
    a = (1, base)
    b = (1, dict(zip(LETTERS, (base[t] for t in FLIP), strict=True)))
    trees = [a]
    for _ in range(2, 8):
        trees.append(join(trees[-1], b))
    ba = join(b, a)
    trees.extend((join(trees[5], ba), join(trees[5], join(ba, a))))
    frames = dict(trees)
    tables = {}
    for batch in batches:
        m = len(batch)
        require(m in WORDS and all(k in frames for k in batch), "invalid batch")
        bins = [0] * (1 << m)
        for word in WORDS[m]:
            terms = [1]
            for k, c in zip(batch, word, strict=True):
                total, single, signed = frames[k][c]
                q = (single - signed) // 2
                terms = [x * (total - q) for x in terms] + [x * q for x in terms]
            bins = [x + y for x, y in zip(bins, terms, strict=True)]
        tables[batch] = bins
    return tables
