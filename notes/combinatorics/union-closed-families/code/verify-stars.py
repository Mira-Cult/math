"""Check the short multiplier tables of linear-triples.md exactly."""

from fractions import Fraction as F
from math import comb
from pathlib import Path
import re


def require(test):
    if not test:
        raise ArithmeticError("failed comparison")


def choose(n, j):
    return comb(n, j) if 0 <= j <= n else 0


def coefficients(m, h, j, r):
    n = h + j
    d = int(j == 0)
    values = [int(h == s) * (int(j == 1) - (m - s) * d)
              for s in range(1, m)]
    values += [(m + 1 - a) * int(n == a - 1) - (3 * a - j) * int(n == a)
               for a in range(1, m)]
    values += [(1 - r) * j * choose(m - j, a - j)
               - r * h * choose(m - 1 - j, a - j - 1)
               for a in range(1, m + 1)]
    if m == 5:
        values += [int(n == 0) - F(".1337") - F(".1214") * d,
                   (j - F(".213")) * choose(m - j, 1 - j)]
    return values


def check_row(m, row, threshold):
    r, g, c, *weights = row
    require(all(y >= 0 and y.denominator == 1 for y in weights))
    for h in range(m + 1):
        for j in range(m - h + 1):
            a = coefficients(m, h, j, r)
            value = sum(v * y for v, y in zip(a, weights, strict=True)) / 10**6
            value += c - int(h + j == 0) + g * int(j == 0)
            require(value > threshold)


def check_six(rows):
    limits = [F(s) for s in (".00020", ".00384", ".00076", ".00104")]
    spec = [(".533", ".20", ".100"), (".667", "1/3", ".074"),
            (".419", ".463", "-.019"), (".533", ".463", ".016")]
    for row, vals, margin in zip(rows, spec, limits, strict=True):
        require(row[:3] == list(map(F, vals)))
        check_row(5, row, margin)

    a = F(29, 100)
    q = F(3, 4) ** 5
    require(F(2, 3) ** 50 < F(1, 2) ** 29)
    require(F(8, 9) ** 100 < F(2, 3) ** 29)
    require(q**100 < (F(".1337") / (1 - a))**71 * (F(".1214") / a)**29)
    b100 = (2 * (1 - a) * q)**100 * (a / (2 * (1 - a)))**29
    require(b100 < F(".2126")**100)
    require(F(4, 3)**100 < F(3, 2)**71)
    for g in range(3):
        for h in range(3):
            if not g + h:
                continue
            power = ((F(3, 4)**g + F(3, 4)**h) / 2)**71
            require(F(".2126")**100 * power < (F(".2") - F(".0064") * (g + h))**100)

    require(1 - (1 - F(3, 4)**3)**2 < F(".667"))
    for v in range(3):
        r = F((".419", ".479", ".533")[v])
        b = F((".213", ".250", ".284")[v])
        require(1 - (1 - q)**(2 - v) * (1 - F(3, 4)**4)**v < r)
        require(b100 * (1 + F(v, 4))**71 < b**100)
        require((1 - F(".419") / r) * b <= F(".032") * v)
        require(b - F(".213") <= F(".038") * v)

    w = rows[2][3:]
    slope = F(".032") * sum(w[8 + s] * comb(4, s) for s in range(5))
    slope += F(".038") * w[-1]
    require(slope / 10**6 <= F(".008725694") < F(".009"))
    for n in (0, 7, 8):
        z = 3 * F(".8")**5 * (1 + F(".008") * n)
        z *= max(F("1.038") - F(".009") * n, F(".968"))
        require(z > F(503, 497))


def check_five(rows):
    spec = [(".3775", ".0711"), (".8", "-.077"), (".48", ".0324"),
            (".55", ".0075"), ("25/39", "-.025")]
    for row, vals in zip(rows, spec, strict=True):
        require(row[:2] == list(map(F, vals)))
        check_row(4, [F(".533"), *row], F(".00007"))

    q, h, b = F(".173"), F(".174"), F(".232")
    require(F(3, 4)**400 < (q / F(".71"))**71 * (h / F(".29"))**29)
    g, p = rows[0][:2]
    slope, t = rows[1][:2]
    require(q + (1 - q) * p <= b)
    require((1 - q) * g + h + (2 * b - h) * t <= 2 * b)
    require((2 * b - h) * slope <= b)
    a, a0 = rows[2][:2]
    v, v0 = rows[3][:2]
    s, s0 = rows[4][:2]
    require((1 - a) * (1 - s0) >= (1 - a0) * v)
    require(3 * (1 - a) * s <= 1)
    z = 3 * (1 - b)**4 * (1 - a0) * (1 - v0)
    require(z / (1 + z) > F(".5005"))


def main():
    path = Path(__file__).resolve().parents[1] / "manuscripts" / "linear-triples.md"
    source = path.read_text(encoding="utf-8")
    # Consume whole fences, including the surrounding displayed mathematics.
    # A closing math fence cannot then be mistaken for a table opener.
    fences = re.findall(r"(?ms)^```([^\n]*)\n(.*?)^```[ \t]*$", source)
    blocks = [body for language, body in fences if not language.strip()]
    tables = [
        [list(map(F, line.split())) for line in block.strip().splitlines()[1:]]
        for block in blocks
    ]
    if len(tables) != 2:
        raise ValueError("expected the two rational certificate tables")
    six, five = tables
    check_six(six)
    check_five(five)
    print("k=6: 4 x 21 comparisons, k=5: 5 x 15 comparisons, scalar bounds passed")


if __name__ == "__main__":
    main()
