"""Check the local argument and generate the two continuous covering problems."""
from fractions import Fraction
from math import comb, factorial
import sys

from eleventh_bound import basis
from seventh import WITNESSES
from sixth import formula


H = 792000
Y = (576794, 170979, 344493, 131671, 393597, 77613, 69009, 151771, 119102)
U = 241050
BETA = (5, 3, 1, 2, 2, 5, 4, 5, 4, 3)
T = 1245952


def nonsingular(rows):
    mat = [list(r) for r in rows]
    assert len(mat) == 10 and all(len(r) == 10 for r in mat)
    for i in range(10):
        j = next(k for k in range(i, 10) if mat[k][i])
        mat[i], mat[j] = mat[j], mat[i]
        for k in range(i + 1, 10):
            mat[k] = [mat[i][i] * x - mat[k][i] * y
                      for x, y in zip(mat[k], mat[i], strict=True)]


def contacts(columns):
    rows = []

    def visit(i, z, p, q):
        assert min(p, q) >= 0
        if i < 0:
            # Every active carry has one equality. Its signs and the
            # slack inequality persist within radius 1/20000 at fixed top.
            assert min(p, q) == 0 < max(p, q)
            assert 20000 * min(abs(x) for x in z) > m * H
            assert 20000 * max(p, q) > 9 * m * H
            if p == 0:
                rows.append(tuple(int(x > 0) for x in z) + (1,))
            else:
                rows.append(tuple(-int(x < 0) for x in z) + (0,))
            return
        col = columns[i]
        assert all(x == 0 for x in col[i + 1:])
        side = -col[i]
        assert side > 0
        for n in range(-((p - z[i]) // side), (q + z[i]) // side + 1):
            v = tuple(x + n * y for x, y in zip(z, col, strict=True))
            visit(i - 1, v, p - max(0, v[i]), q - max(0, -v[i]))

    for m in range(1, (H - 1) // U + 1):
        visit(8, tuple(m * y for y in Y), H - m * U, H)
    nonsingular(rows)
    assert all(b > 0 for b in BETA)
    assert tuple(sum(b * x for b, x in zip(BETA, col, strict=True))
                 for col in zip(*rows, strict=True)) == (0,) * 9 + (22,)


def main(k):
    # The orders h = 0 mod 30 suffice.
    assert (5, tuple(a for a, _ in formula()[0][::-1])) == sorted(WITNESSES)[0]
    scale, old = basis(0)
    assert H == 22 * scale and len(old) == 9
    columns = [tuple(22 * x for x in c) for c in old]
    assert all(0 < y < -columns[i][i] for i, y in enumerate(Y))
    assert 3 * U < H < 4 * U
    contacts(columns)

    printed = Fraction(sum(comb(10, i) * comb(11, i) * 2**i for i in range(11)),
                       2**11 * factorial(11))
    previous = Fraction(1075251541, 379687500000) * Fraction(U, H)
    assert printed == Fraction(2052737, 9083289600)
    assert previous == Fraction(1727929226387, 2004750000000000)
    assert previous * Fraction(T, 6 * H) - printed == Fraction(
        63615604313747, 266744016000000000000000)

    if k == 11:
        print(10 * H, 10 * U)
        for c in columns:
            print(*(10 * x for x in c))
        print(*(10 * y for y in Y))
    else:
        print(6 * H, T)
        for c in columns:
            print(*(6 * x for x in c), 0)
        print(*(-6 * x for x in Y + (U,)))


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 2 or sys.argv[1] not in ("11", "12"):
        raise SystemExit("Run python3 -B first_failure.py [11 or 12] with assertions")
    main(int(sys.argv[1]))
