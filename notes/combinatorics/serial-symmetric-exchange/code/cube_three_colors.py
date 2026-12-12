"""Exact color and cone checks for the three-label completion theorem."""
from itertools import permutations, product

# Permutations of 0,1,2 in lexicographic order.
EVEN = {0, 3, 4}
ODD = {1, 2, 5}
PAIRS = tuple(permutations(range(6), 2))
TARGET = (5, -1, -2, 5, 5, -12)


def parity(i):
    return i in ODD


def disjoint(a, b):
    """The first colors avoid both second colors."""
    return a[0] != b[1] and b[0] != a[1]


def step(a, b):
    # In the checks below, consecutive repetitions need not be used.
    if a == b or not disjoint(a, b):
        return False
    if a[0] != b[0] and a[1] != b[1]:
        return all(parity(x) != parity(y) for x, y in zip(a, b))
    return True


NEXT = {a: tuple(b for b in PAIRS if step(a, b)) for a in PAIRS}


def three(a, b, c):
    if not disjoint(a, c):
        return False
    # With fixed opposite parities on the two sides the changing side
    # cannot switch in the middle.
    if (parity(a[0]) != parity(a[1])
            and all(parity(x) == parity(y) == parity(z)
                    for x, y, z in zip(a, b, c))):
        return a[0] == b[0] == c[0] or a[1] == b[1] == c[1]
    return True


def chains(prefix):
    if len(prefix) == 5:
        yield prefix
        return
    for c in NEXT[prefix[-1]]:
        if len(prefix) >= 2 and not three(prefix[-2], prefix[-1], c):
            continue
        if len(prefix) >= 3 and c == prefix[-3][::-1]:
            continue
        yield from chains(prefix + (c,))


def connected(chain):
    seen = {0}
    for _ in range(5):
        for x, y in chain:
            if x in seen or y in seen:
                seen.update((x, y))
    return len(seen) == 6


def tree_check():
    # Representatives up to permutations within the two parity classes.
    checked = 0
    for first in ((0, 3), (1, 2), (0, 1), (1, 0)):
        for chain in chains((first,)):
            if not connected(chain):
                continue
            checked += 1
            if (EVEN <= {p for p, q in chain}
                    and ODD <= {q for p, q in chain}):
                raise RuntimeError(("color tree", chain))
    return checked


def cross(a, b):
    x, y, z = a
    i, j, k = b
    return y*k - z*j, z*i - x*k, x*j - y*i


def dot(a, b):
    return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]


def middle(first):
    """The three middle pairs when endpoints are opposite."""
    last = first[::-1]
    for x in NEXT[first]:
        for y in NEXT[x]:
            if not three(first, x, y) or not disjoint(y, last):
                continue
            for z in NEXT[y]:
                if not step(z, last):
                    continue
                if three(x, y, z) and three(y, z, last):
                    yield x, y, z


def jump(first, triple, side, anchor):
    """The forbidden pattern specified by the matroid check."""
    if side is None:
        return False
    x, y, z = triple
    third, = (ODD if parity(first[0]) else EVEN) - set(first)
    return (y[1-side] == anchor and
            ((x[side] == third and x[1-side] == first[1-side]) or
             (z[side] == third and z[1-side] == first[side])))


def cone_check(first):
    # Quotient by TARGET and the vector for the endpoint pair.
    def priority(j):
        return parity(first[0]) == parity(first[1]) == parity(j), j

    k, *rows = sorted(set(range(6)) - set(first), key=priority)

    def project(pair):
        i, j = pair
        v = [int(x == i) - int(x == j) for x in range(6)]
        return tuple(TARGET[k]*v[r] - v[k]*TARGET[r] for r in rows)

    image = {p: project(p) for p in PAIRS}
    normals = {cross(x, y) for x in image.values() for y in image.values()}
    normals.discard((0, 0, 0))
    cones = []
    for triple in middle(first):
        a, b, c = (image[t] for t in triple)
        det = dot(a, cross(b, c))
        if det:
            cones.append((triple, det, cross(b, c), cross(c, a), cross(a, b)))

    if parity(first[0]) != parity(first[1]):
        needed = {(None, None)}
    else:
        others = EVEN if parity(first[0]) else ODD
        needed = set(product(range(2), others))
    total = len(needed)

    # Seek the projection t of the NEGATIVE center value. Avoid the span
    # of every independent pair, then membership in any full-dimensional
    # cone is determined by Cramer's rule.
    for t in product(range(-5, 6), repeat=3):
        if any(dot(t, n) == 0 for n in normals):
            continue
        hit = [triple for triple, det, u, v, w in cones
               if dot(t, u)*det > 0 and dot(t, v)*det > 0 and dot(t, w)*det > 0]
        needed = {(s, a) for s, a in needed
                  if any(not jump(first, triple, s, a) for triple in hit)}
        if not needed:
            return total
    raise RuntimeError(("missing center", first, needed))


def main():
    print("connected five-pair chains", tree_check(), "target failures 0")
    print("center requirements", sum(cone_check(a) for a in PAIRS),
          "missing centers 0")


if __name__ == "__main__":
    main()
