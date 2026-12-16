"""Exact checks of the three-probe wordwise transfer and its dual."""
from collections import defaultdict
from itertools import combinations, product
from random import Random

S = (-1, 1)
WORD = tuple(product(S, repeat=7))
COINS = tuple(product(range(4), S, S))


def idx(b, c):
    return 3 + (b == 1) * 2 + (c == 1)


def adapt(x):
    b = x[0]
    return x[idx(b, x[1 + (b == 1)])]


def simulate(x, kind, b, c):
    b0 = x[0]
    if kind == 0:
        return x[idx(b0, b if b0 == -1 else c)]
    s = x[1 + (b == 1)]
    if kind == 1:
        return x[idx(b, s)]
    z = x[idx(b, c)]
    if kind == 2:
        return b0 * b * s * c * z
    return z if b0 == b and s == c else -z


def dual(x):
    r = x[0]
    return sum(x[idx(b, c)] * (1 + 2*b*r + 2*c*x[1+(b == 1)] +
               3*b*c*r*x[1+(b == 1)]) for b, c in product(S, repeat=2))


def main():
    for x in WORD:
        assert sum(simulate(x, *c) for c in COINS) == 6*adapt(x)
        assert dual(x)*adapt(x) == abs(dual(x))
    assert sum(map(lambda x: abs(dual(x)), WORD)) == 8*len(WORD)
    best = 0
    equality = 0
    for ids in combinations(range(7), 3):
        fiber = defaultdict(int)
        for x in WORD:
            fiber[tuple(x[i] for i in ids)] += dual(x)
        val = sum(map(abs, fiber.values()))
        assert val <= 3*len(WORD)
        equality += val == 3*len(WORD)
        best = max(best, val)
    assert best == 3*len(WORD)
    rng = Random(146)
    subs = 0
    cumulative = 0
    for _ in range(500):
        # First 3 inputs are selectors and last 4 are signed data literals.
        # Either may be constant; repeated physical coordinates are allowed.
        spec = tuple((rng.randrange(-1, 4), rng.choice(S)) for _ in range(7))
        def lift(y):
            return tuple(sign if k < 0 else sign*y[k] for k, sign in spec)
        for y in product(S, repeat=4):
            x = lift(y)
            assert sum(simulate(x, *c) for c in COINS) == 6*adapt(x)
            cumulative += 1
        subs += 1
    print(f"address words={len(WORD)} coins_per_word={len(COINS)}")
    print(f"three-probe sets=35 tight sets={equality} max dual sum={best} denominator={len(WORD)}")
    print(f"signed-literal/constant substitutions={subs} input pairs={cumulative}")


if __name__ == "__main__":
    main()
