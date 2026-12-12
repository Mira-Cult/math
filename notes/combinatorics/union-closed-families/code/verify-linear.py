"""Integer checks for linear-generators.md (the union-closed sets conjecture).

The witness rows are (X,C,U,lambda_1,...) at successive k starting
with k=9. Further lambda coefficients are zero.
"""

from math import comb


CERTIFICATES_5 = (
    (6, 10, 2, 1),
    (49, 100, 18, 12, 6),
    (43, 100, 15, 13, 6),
    (38, 100, 13, 14, 7),
    (34, 100, 11, 15, 7),
    (30, 100, 10, 15, 7),
    (273, 1000, 86, 156, 74),
    (25, 100, 8, 16, 7),
    (23, 100, 7, 16, 7),
    (21, 100, 7, 16, 7),
    (198, 1000, 66, 165, 74),
    (18, 100, 6, 17, 7),
    (17, 100, 5, 17, 7),
    (15, 100, 5, 17, 7),
)

CERTIFICATES_6 = (
    (67, 100, 20, 6),
    (59, 100, 19, 7, 4),
    (53, 100, 18, 7, 4),
    (48, 100, 18, 7, 4),
    (44, 100, 17, 7, 4),
    (41, 100, 17, 7, 4),
    (38, 100, 15, 7, 4),
    (344, 1000, 133, 78, 43),
    (316, 1000, 118, 81, 48, 29),
    (292, 1000, 106, 83, 49, 30),
    (2710, 10000, 954, 853, 506, 306),
    (2526, 10000, 866, 871, 515, 312),
    (2363, 10000, 791, 887, 524, 317),
    (222, 1000, 73, 90, 53, 32),
    (2086, 10000, 669, 915, 538, 324),
    (1968, 10000, 619, 928, 543, 326),
    (186, 1000, 57, 94, 55, 33),
    (176, 1000, 53, 95, 55, 33),
    (169, 1000, 53, 95, 55, 33),
    (162, 1000, 53, 95, 55, 32),
    (156, 1000, 53, 96, 55, 32),
    (151, 1000, 55, 95, 54, 32),
    (15, 100, 6, 9, 5, 3),
    (143, 1000, 58, 94, 53, 31),
    (14, 100, 6, 9, 5, 3),
    (136, 1000, 63, 92, 52, 30),
    (13, 100, 6, 9, 5, 3),
    (126, 1000, 60, 92, 52, 29),
    (119, 1000, 55, 94, 54, 35, 22),
    (114, 1000, 52, 96, 55, 36, 22),
    (108, 1000, 48, 97, 55, 36, 22),
    (96, 1000, 33, 102, 58, 38, 24),
    (91, 1000, 31, 103, 58, 38, 24),
    (87, 1000, 29, 104, 59, 38, 23),
    (84, 1000, 27, 105, 59, 38, 23),
    (80, 1000, 26, 106, 59, 38, 23),
    (77, 1000, 24, 106, 59, 38, 23),
    (74, 1000, 23, 105, 56, 30),
    (71, 1000, 22, 106, 56, 30),
    (69, 1000, 20, 106, 56, 30),
    (66, 1000, 19, 107, 56, 30),
    (64, 1000, 18, 107, 56, 30),
    (61, 1000, 17, 108, 56, 30),
    (59, 1000, 16, 108, 56, 29),
    (57, 1000, 16, 109, 56, 29),
)


def check(k, s, r, x, b, c, u=0, *lambdas):
    """Check all truncated classes at a single vertex."""
    if x <= 0 or min(b, c, u, *lambdas) < 0 or len(lambdas) >= k:
        raise ValueError("invalid coefficients")
    penalty = (0, *lambdas, *([0] * (k - len(lambdas))))
    q = 2 ** (r - 1) - 1
    count = 0
    for h in range(k + 1):
        # Score of the absent state.
        total = k * x + u * (s - 1) * h
        for j in range(k - h + 1):
            n = h + j
            if n:
                # Score at a present state with n active edges.
                value = (k - 2 * n) * x - (k - n) * u
                if n == 1:
                    value -= c * (2 * (r - 1) if h else r - 2)
                else:
                    value += 2 * j * c
                    value += b * (s * (h * (j == 0) + (j == 1)) - h)
                value += (k - n) * penalty[n] - n * q * penalty[n - 1]
                total += comb(k - h, j) * value
            if total < 0:
                raise ArithmeticError((k, s, r, h, j, total))
            count += 1
    return count


def main():
    small = 0
    # (least permitted k, s, r, coefficient of B, coefficient of C)
    ranges = [(3, 4, 5, 1, 2)]
    ranges.extend((3, r - 1, r, 1, 1) for r in range(6, 9))
    ranges.extend((4, r, r, 1, 1) for r in range(9, 17))
    ranges.extend((5, r, r, 2, 1) for r in range(17, 19))
    for least, s, r, b, c in ranges:
        for k in range(least, 9):
            # Multiply by k-1 to clear the vertex denominator.
            small += check(k, s, r, c * (r - 1), b * (k - 1), c * (k - 1))
    print("weighted truncations", small)
    for s, r, cutoff, rows in (
        (4, 5, 23, CERTIFICATES_5),
        (6, 6, 54, CERTIFICATES_6),
    ):
        if len(rows) != cutoff - 9:
            raise ValueError("missing degree")
        count = 0
        for k, (x, c, u, *lambdas) in enumerate(rows, 9):
            count += check(k, s, r, x, 0, c, u, *lambdas)
        q = 2 ** (r - 1) - 1
        if 2 * ((q + 1) ** (cutoff - 1) - q ** (cutoff - 1)) < (
            cutoff * (r - 1) * q ** (cutoff - 2)
        ):
            raise ArithmeticError("failed large-degree comparison")
        print("maximum rank", r, "truncations", count, "cutoff", cutoff)


if __name__ == "__main__":
    main()
