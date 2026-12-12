"""Direct greedy construction for 2 <= h <= 29. See ALL_ORDERS.md."""
from sixth import dot, evaluate, fifth_digits, formula


def next_term(g, h):
    """g contains the positive terms in descending order, ending with 1."""
    start, stop = g[0] + 1, h * g[0] + 1
    blocked = bytearray(stop + 1)
    ones = b"\x01" * (2 * h + 1)

    def mark(i, base, p, n):
        if i == len(g) - 1:
            # Every allowed units coefficient occurs.
            low, high = max(start, base - n), base + p
            if low <= high:
                blocked[low:high + 1] = ones[:high + 1 - low]
            return
        if base + p * g[i] < start:
            return
        for a in range(-n, p + 1):
            mark(i + 1, base + a * g[i], p - max(a, 0), n + min(a, 0))

    def hit(i, target, p, n):
        if target < -n * g[i] or target > p * g[i]:
            return False
        if i == len(g) - 1:
            return True
        return any(hit(i + 1, target - a * g[i], p - max(a, 0), n + min(a, 0))
                   for a in range(-n, p + 1))

    mark(0, 0, h, h - 1)
    x = blocked.index(0, start)
    while any(hit(0, r * x, h, h - r) for r in range(2, h * g[0] // x + 1)):
        x = blocked.index(0, x + 1)
    return x


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    terms = []
    for h in range(2, 30):
        g = (1,)
        while len(g) < 6:
            g = (next_term(g, h),) + g
        prior = dot(g[2:][::-1], fifth_digits(h))
        assert g[1] == (153 if h == 4 else prior)
        terms.append(g[0])
        print(h, *g[::-1])

    table = formula()
    assert terms[:9] == [30, 124, 368, 926, 2214, 4181, 8043, 13818, 23614]
    assert terms[9:] == [evaluate(h, table) for h in range(11, 30)]
    exceptional = [h for h, a in enumerate(terms, 2) if a != evaluate(h, table)]
    assert exceptional == [3, 4, 5, 7, 9, 10]
    assert evaluate(10, table) == 23180
    assert all(a < b for a, b in zip(terms, terms[1:] + [evaluate(30, table)]))
    print("Direct orders 2 to 29 and strict increase through 30 checked")


if __name__ == "__main__":
    main()
