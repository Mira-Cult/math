"""Verify independence in the five-coordinate factors and all side codes."""

from collections import Counter, defaultdict
from functools import cache
from itertools import chain, product
from math import prod

LABELS = "BNADOHV"
EDGES = {xy for edge in "BO BH BV NA ND NO NH NV AD AH DV".split()
         for xy in (edge, edge[::-1])}
STRIDES = (1, 7, 49, 343, 2401)
LIMIT = 7 ** 5
UNIVERSE = (1 << LIMIT) - 1
LOW = {s: UNIVERSE // ((1 << (7 * s)) - 1) * ((1 << s) - 1) for s in STRIDES}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def plus(bits, step):
    """Rotate the base-seven digit of weight step by one, on a set of points."""
    end = LOW[step] << (6 * step)
    return ((bits & end) >> (6 * step)) | ((bits & ~end) << step)


def closed(bits):
    """Union of closed neighborhoods, including the original set."""
    for s in STRIDES:
        start = LOW[s]
        minus = ((bits & start) << (6 * s)) | ((bits & ~start) >> s)
        bits |= plus(bits, s) | minus
    return bits


def independent(points):
    """Return a bitset after checking that all translated binary cubes are disjoint."""
    bits = 0
    for x in points:
        require(type(x) is int and 0 <= x < LIMIT, "invalid five-coordinate point")
        require(not (bits >> x & 1), "repeated point")
        bits |= 1 << x
    box = bits
    for s in STRIDES:
        other = plus(box, s)
        require(not box & other, "overlapping binary cubes")
        box |= other
    return bits


def transform(x, width):
    a, b, c, d, e = (x // s % 7 for s in STRIDES)
    y = (2 - b, d, a, 2 - c, e) if width == 2 else (a, 2 - c, e, b, 2 - d)
    return sum(s * (v % 7) for s, v in zip(STRIDES, y))


def base(seed):
    h, v = seed["PH"], seed["PV"]
    h_ball, v_ball = closed(independent(h)), closed(independent(v))
    o = [x for x, _ in seed["private_pairs"]]
    b = sorted(set(seed["I0"]) - set(o))
    x = seed["X"]
    a = [p for p in x if v_ball >> p & 1]
    d = [p for p in x if h_ball >> p & 1]
    n = sorted(set(x) - set(a) - set(d))
    factors = dict(zip(LABELS, (b, n, a, d, o, h, v), strict=True))
    sets = {k: independent(f) for k, f in factors.items()}
    for i, j in EDGES:
        require(not closed(sets[i]) & sets[j], f"base edge {i}{j}")
    return factors, closed(sets["N"]), closed(sets["A"] | sets["D"])


def check_ten(factors, even, odd, edits):
    """Build the exchanged side code and check all final fibers directly."""
    images = {k: [transform(x, 2) for x in f] for k, f in factors.items()}
    fibers = defaultdict(set)
    for a, b in "BB HD VA DV AH ON NO".split():
        for x in images[a]:
            fibers[x].update(images[b])
    for line in edits.splitlines():
        if line.strip() and not line.startswith("#"):
            sign, i, j = line.split()
            x, y = int(i), int(j)
            require(sign in ("+", "-") and 0 <= x < LIMIT, "invalid exchange")
            if sign == "+":
                fibers[x].add(y)
            else:
                fibers[x].remove(y)
    sets = {x: independent(f) for x, f in fibers.items() if f}
    support = sum(1 << x for x in sets)
    j = q = 0
    for x, f in sets.items():
        neighbors = closed(1 << x) & support & ((1 << x) - 1)
        banned = closed(f)
        while neighbors:
            top = neighbors.bit_length() - 1
            require(not banned & sets[top], "ten-coordinate fiber conflict")
            neighbors ^= 1 << top
        hits = (even if even >> x & 1 else 0) | (odd if odd >> x & 1 else 0)
        j += f.bit_count()
        q += (f & ~hits).bit_count()
    return j, q


def conflict_index(rows, separates):
    """Return a function finding rows without a certified separating slot."""
    columns = []
    for entries in zip(*rows, strict=True):
        classes = defaultdict(int)
        for i, value in enumerate(entries):
            classes[value] |= 1 << i
        columns.append(classes)

    @cache
    def at(j, x):
        return sum(mask for y, mask in columns[j].items() if not separates(x, y))

    def matches(row):
        require(len(row) == len(columns), "rectangle width")
        bits = (1 << len(rows)) - 1
        for j, x in enumerate(row):
            bits &= at(j, x)
        return bits

    return matches


def separated_rows(rows, separates):
    """Check all pairs by intersecting the masks of nonseparating columns."""
    matches = conflict_index(rows, separates)
    for i, row in enumerate(rows):
        require(matches(row) == 1 << i, f"rectangle conflict in row {i}")


def profile(f, even, odd):
    hist = Counter()
    for p in f:
        x = transform(p, 3)
        hist[(even >> x & 1) + 2 * (odd >> x & 1)] += 1
    e, o = hist[1], hist[2]
    return len(f), len(f) - hist[0], e + o, e - o


def expand(library, edit):
    """Decode changed factors and numbered lists of Cartesian products."""
    for parent, *toggles in edit["factors"]:
        require(-1 <= parent < len(library), "unknown parent factor")
        start = set() if parent == -1 else set(library[parent])
        library.append(sorted(start.symmetric_difference(toggles)))
    values = [[(i,)] for i in range(len(library) + 1)]
    for rule in edit["rules"]:
        rows = []
        for term in rule:
            require(term and all(0 <= i < len(values) for i in term), "invalid product")
            for factors in product(*(values[i] for i in term)):
                rows.append(tuple(chain.from_iterable(factors)))
        values.append(rows)
    roots = edit["roots"]
    require(len(roots) == 7 and all(0 <= i < len(values) for i in roots), "side roots")
    return {width: values[i] for width, i in enumerate(roots, 3)}


def side_codes(data, edit, count):
    """Return base and side weights plus the base relations and parity profiles."""
    seed, cert = data["bpz_seed"], data["certificate"]
    f, even, odd = base(seed)
    size = {k: count.count(len(v), 5) for k, v in f.items()}
    j, q = check_ten(f, even, odd, data["exchanges"])
    sides = {2: (count.count(j - q, 10), count.count(q, 10))}
    z = sorted(set(f["N"]) - {4092, 15643} | {6494, 15685})
    library = [f[a] for a in LABELS] + [z] + cert["factors"]
    codes = expand(library, edit) if edit else {int(k): v for k, v in cert["rows"].items()}
    sets = [independent(points) for points in library]
    balls = [closed(bits) for bits in sets]
    table = [[not ball & y for y in sets] for ball in balls]
    profiles = [profile(points, even, odd) for points in library]
    wildcard = len(library)
    profiles.append((1, 1, 0, 0))

    def separates(x, y):
        return x != wildcard and y != wildcard and table[x][y]

    for width, rows in codes.items():
        limit = wildcard + int(bool(edit))
        require(all(len(t) == width and all(0 <= x < limit for x in t) for t in rows),
                "invalid side row")
        separated_rows(rows, separates)
        p_mass = q_mass = 0
        for row in rows:
            total, nonempty, singleton, signed = map(prod, zip(*(profiles[a] for a in row)))
            q = total - nonempty + (singleton - signed) // 2
            fixed = 5 * (width - row.count(wildcard))
            p_mass += count.count(total - q, fixed, 5 * width - fixed)
            q_mass += count.count(q, fixed, 5 * width - fixed)
        sides[width] = p_mass, q_mass
    return size, sides, ([row[:8] for row in table[:8]], profiles[:8])
