"""Generate all inputs for first_descent.cpp. See FIRST_DESCENT.md."""
from sixth import dot, evaluate, fifth_digits, formula
from small import next_term


def places(h, table):
    if h < 11:
        descending = (1,)
        while len(descending) < 6:
            descending = (next_term(descending, h),) + descending
        return descending[::-1]
    g = (1, h + 1, h * h + h + 1, h * h * ((h + 3) // 2) + (3 * h + 2) // 2)
    return g + (dot(g, fifth_digits(h)), evaluate(h, table))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    table = formula()
    for h in range(2, 247):
        print(h, *places(h, table))
