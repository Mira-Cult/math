"""Additional certificate for linear-generators.md when r=7."""
from math import comb


def witness(k):
    # x, b, zeta, w_2, t. w_1=b.
    for end, row in (
        (13, (6, 9, 20, 4, 0)),
        (18, (1, 6, 15, 3, 0)),
        (23, (7, 32, 123, 25, 4)),
        (27, (5, 18, 95, 18, 4)),
        (31, (9, 58, 335, 58, 15)),
        (34, (1, 7, 46, 7, 2)),
        (37, (1, 13, 90, 13, 4)),
        (39, (1, 24, 178, 24, 8)),
    ):
        if k <= end:
            return row
    return 0, 757 - k, (k - 1) * (k + 242) // 2, 757 - k, 8 * k - 62


def main():
    count = 0
    for k in range(9, 124):
        x, b, zeta, l2, t = witness(k)
        if min(x, zeta, l2, t, b - l2) < 0 or x + b <= 0:
            raise ValueError("invalid witness")
        w = (0, b, l2) + (0,) * k
        for h in range(k + 1):
            total = k * x + (k - h) * w[h] + h * w[h - 1]
            for j in range(k - h + 1):
                n = h + j
                if n:
                    v = x * (k - 2 * n) + (k - n) * w[n] - 7 * n * w[n - 1]
                    if n == 1:
                        v += (k - 1) * t - zeta * (12 if h else 5)
                    else:
                        v += b * (7 * (h * (j == 0) + (j == 1)) - h)
                        v += 2 * j * zeta
                        if n == 2:
                            v -= 126 * t
                    total += comb(k - h, j) * v
                if total < 0:
                    raise ArithmeticError((k, h, j, total))
                count += 1
    if 2 * (64**123 - 63**123) < 124 * 6 * 63**122:
        raise ArithmeticError("failed cutoff")
    print("rank 7 truncations", count, "cutoff 124")


if __name__ == "__main__":
    main()
