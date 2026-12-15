"""Exhaust both mixed-minor tests for the two examples of prescribed-four.md."""

from itertools import combinations

# Addition is XOR.  In GF(4) the labels 2 and 3 denote z and z+1
# modulo z^2+z+1.  The first two labels also implement GF(2).
MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
INV = (None, 1, 3, 2)


def examples():
    u = "0011 1101 1110 1000 0100 0010 1101 0011"
    v = "1000 0010 0001 0111 1011 1100 1100 0111"
    yield "GF(2)", [tuple(map(int, c)) for c in u.split()], [
        tuple(map(int, c)) for c in v.split()
    ]

    p = [tuple(MUL[MUL[i][i]][i ^ j] for j in range(4)) for i in (1, 2, 3)]
    e = [tuple(int(i == j) for j in range(4)) for i in (1, 2, 3)]
    w = [(1, 1, 1, 1)]
    yield "GF(4)", p + e + w, e + p + w


def reduce_rows(rows):
    """Return reduced row echelon form and pivot positions."""
    a = [list(row) for row in rows]
    pivots = []
    for j in range(len(a[0]) if a else 0):
        i = len(pivots)
        p = next((h for h in range(i, len(a)) if a[h][j]), None)
        if p is None:
            continue
        a[i], a[p] = a[p], a[i]
        scale = MUL[INV[a[i][j]]]
        a[i] = [scale[x] for x in a[i]]
        for h, row in enumerate(a):
            if h != i and row[j]:
                scale = MUL[row[j]]
                a[h] = [x ^ scale[y] for x, y in zip(row, a[i])]
        pivots.append(j)
    return a, pivots


def complete(u, v):
    """The inputs are lists of columns. Return the rows of D."""
    n = len(u)
    rows = list(zip(*u))
    a, pivots = reduce_rows(zip(*v))
    if len(pivots) != 4:
        raise ValueError("V has rank less than four")
    for j in range(n):
        if j not in pivots:
            vector = [0] * n
            vector[j] = 1
            for i, pivot in enumerate(pivots):
                vector[pivot] = a[i][j]
            rows.append(vector)
    for i, row in enumerate(rows):
        product = [0] * 4
        for x, column in zip(row, v):
            product = [a ^ MUL[x][b] for a, b in zip(product, column)]
        if product != [int(j == i) for j in range(4)]:
            raise ValueError("D times transpose(V) is incorrect")
    return rows


def count_paths(d):
    """Count paths by their final row and column sets at each level."""
    n = len(d)
    indices = range(n)
    target = tuple(range(4))

    def valid(i, j):
        _, pivots = reduce_rows([d[r][c] for c in j] for r in i)
        return len(pivots) == len(i)

    counts = {((), ()): 1}
    endpoints = prescribed = 0
    for k in range(1, n + 1):
        subsets = list(combinations(indices, k))
        complement = {s: tuple(x for x in indices if x not in s) for s in subsets}
        parents = {s: list(combinations(s, k - 1)) for s in subsets}
        current = {}
        for i in subsets:
            for j in subsets:
                if not valid(i, j) or not valid(complement[i], complement[j]):
                    continue
                count = sum(counts.get((a, b), 0) for a in parents[i] for b in parents[j])
                current[i, j] = count
                if i == target:
                    endpoints += 1
                    prescribed += count
        counts = current
    return endpoints, prescribed, sum(counts.values())


def main():
    for field, u, v in examples():
        d = complete(u, v)
        endpoints, prescribed, full = count_paths(d)
        print(field, "rank", len(d), "endpoints", endpoints,
              "prescribed paths", prescribed, "full paths", full)
        if not endpoints or prescribed or not full:
            raise ValueError("unexpected exchange counts")


if __name__ == "__main__":
    main()
