"""Finite replay of the two unary encodings and the summary compression.

A small integer stands for a fixed-width field of unary bits. The decoder
has no word or position input. The independent oracle scans the word.
"""

from itertools import combinations, product
from random import Random
from typing import NamedTuple


class Label(NamedTuple):
    letter: int
    left: tuple
    right: tuple
    counts: tuple


class Code(NamedTuple):
    at_x: Label
    at_i: Label
    side: int
    write: int
    tests: tuple


class Program:
    def __init__(self, d, single):
        self.single = single
        self.maps = tuple(product(range(d), repeat=d))
        self.index = {f: i for i, f in enumerate(self.maps)}
        self.identity = self.index[tuple(range(d))]
        self.rank = tuple(len(set(f)) for f in self.maps)
        self.mul = tuple(
            tuple(self.index[tuple(g[q] for q in f)] for g in self.maps)
            for f in self.maps
        )
        self.ranks = range(1, d + 1)
        self.thresholds = range(2, d + 1)
        self.modulus = d + 1
        self.keys = tuple(
            (r, f) for r in self.ranks for f, k in enumerate(self.rank) if k >= r
        )
        self.slot = {key: i for i, key in enumerate(self.keys)}
        self.base = {r: self.slot[r, self.identity] for r in self.ranks}
        blank = (self.identity,) * len(self.keys)
        label = Label(self.identity, blank, blank, (0,) * (d - 1) if single else ())
        self.empty = Code(label, label, 0, self.identity, (False,) * (d - 1))

    def marked(self, z, r):
        return self.rank[self.mul[z.left[self.base[r]]][z.letter]] < r

    def visited(self, z):
        return [r for r in reversed(self.ranks) if self.rank[z.right[self.base[r]]] == r]

    def tuple_tests(self, old, a, b):
        """Literally enumerate ordered witnesses, without greedy matching."""
        ranks = self.visited(old[a])
        return tuple(
            t < len(ranks) and any(
                all(self.marked(old[p], ranks[j]) for j, p in enumerate(points))
                for points in combinations(range(a + 1, b), t)
            )
            for t in range(1, len(self.ranks))
        )

    def earlier(self, z, r, f, g):
        return self.rank[self.mul[f][z.right[self.slot[r, g]]]] < r

    def distinct_times(self, z, r, seeds):
        reps = []
        for f in seeds:
            if all(self.earlier(z, r, f, g) or self.earlier(z, r, g, f) for g in reps):
                reps.append(f)
        return len(reps)

    def single_test(self, old, a, b, r):
        z = old[a]
        if self.rank[z.right[self.base[1]]] >= r:
            return False
        seeds = [self.identity]
        for level in self.ranks:
            if level >= r:
                f = self.mul[z.left[self.base[level]]][z.letter]
                if self.rank[f] >= r:
                    seeds.append(f)
        k = self.distinct_times(z, r, seeds)
        residue = (z.counts[r - 2] + k) % self.modulus
        return any(
            self.marked(old[p], r) and old[p].counts[r - 2] == residue
            for p in range(a + 1, b)
        )

    def tests(self, old, a, b):
        if self.single:
            return tuple(self.single_test(old, a, b, r) for r in self.thresholds)
        return self.tuple_tests(old, a, b)

    def recover(self, left, right, bits):
        if self.single:
            r = 1 + bits.count(False)
        else:
            r = self.visited(left)[bits.count(True)]
        h = right.left[self.base[r]]
        seed = self.mul[h][right.letter]
        z = self.identity
        if self.rank[seed] >= r:
            z = self.mul[right.letter][right.right[self.slot[r, seed]]]
        undo = {self.maps[z][q]: q for q in set(self.maps[h])}
        assert len(undo) == r
        return self.index[tuple(undo[q] for q in self.maps[left.right[self.base[r]]])]

    def before_tail(self, center, r, write, through_x):
        """N_H(x). None denotes x=i, so only immediate failures count."""
        immediate = False
        seeds = []
        for level in self.ranks:
            if level < r:
                continue
            g = self.mul[center.left[self.base[level]]][write]
            if self.rank[g] < r:
                immediate = True
            elif (through_x is not None and self.rank[self.mul[g][through_x]] < r
                  and self.earlier(center, r, g, self.identity)):
                seeds.append(g)
        return int(immediate) + self.distinct_times(center, r, seeds)

    def decode(self, code):
        here, center, side, write, bits = code
        left, right, counts = here.left, here.right, here.counts
        m, rank = self.mul, self.rank
        through_x = None
        if side < 0:
            u = self.recover(here, center, bits)
            ua = m[u][write]
            values = []
            for j, (r, f) in enumerate(self.keys):
                if rank[m[f][u]] < r:
                    value = right[j]
                elif rank[m[f][ua]] < r:
                    value = u
                else:
                    value = m[ua][center.right[self.slot[r, m[f][ua]]]]
                values.append(value)
            right = tuple(values)
        elif side > 0:
            u = self.recover(center, here, bits)
            au = m[write][u]
            through_x = m[u][here.letter]
            values = []
            for j, (r, f) in enumerate(self.keys):
                if rank[m[u][f]] < r:
                    value = left[j]
                elif rank[m[au][f]] < r:
                    value = u
                else:
                    value = m[center.left[self.slot[r, m[au][f]]]][au]
                values.append(value)
            left = tuple(values)
        if self.single and side >= 0:
            counts = tuple(
                (counts[r - 2] + self.before_tail(center, r, write, through_x)
                 - self.before_tail(center, r, center.letter, through_x)) % self.modulus
                for r in self.thresholds
            )
        return Label(here.letter if side else write, left, right, counts)

    def transition(self, old, i, write):
        """All physical fields and the answer read only decoded old labels."""
        out = []
        for x, z in enumerate(old):
            bits = self.empty.tests if x == i else self.tests(old, min(i, x), max(i, x))
            out.append(Code(z, old[i], (x > i) - (x < i), write, bits))
        pre = old[i].left[self.base[1]]
        post = old[i].right[self.base[1]]
        answer = self.mul[self.mul[pre][write]][post]
        return out, answer

    def scan(self, word):
        """Follow each starting state. Do not use the composition table."""
        def end(q):
            for f in word:
                q = self.maps[f][q]
            return q

        return tuple(end(q) for q in range(len(self.ranks)))

    def check_compression(self, left, right):
        """Reconstruct all seeded fields using only unseeded fields (SIZE.md)."""
        short_left = tuple(left[self.base[r]] for r in self.ranks)
        short_right = tuple(right[self.base[r]] for r in self.ranks)
        for j, (r, f) in enumerate(self.keys):
            assert left[j] == next(v for v in short_left if self.rank[self.mul[v][f]] >= r)
            assert right[j] == next(v for v in short_right if self.rank[self.mul[f][v]] >= r)

    def oracle(self, word):
        """Recompute every field by direct enumeration of segments."""
        n = len(word)
        runs = {(s, t): self.scan(word[s:t]) for s in range(n + 1) for t in range(s, n + 1)}
        out = []
        counts = [0] * len(self.thresholds) if self.single else []
        for x, letter in enumerate(word):
            left = tuple(
                self.index[next(runs[s, x] for s in range(x + 1)
                                if len({self.maps[f][q] for q in runs[s, x]}) >= r)]
                for r, f in self.keys
            )
            right = tuple(
                self.index[next(runs[x + 1, t] for t in range(n, x, -1)
                                if len({runs[x + 1, t][q] for q in self.maps[f]}) >= r)]
                for r, f in self.keys
            )
            if self.single:
                for r in self.thresholds:
                    if any(len(set(runs[s, x])) >= r > len(set(runs[s, x + 1]))
                           for s in range(x + 1)):
                        counts[r - 2] = (counts[r - 2] + 1) % self.modulus
            self.check_compression(left, right)
            out.append(Label(letter, left, right, tuple(counts)))
        return tuple(out)

    def check_intervals(self, word, old):
        for a, b in combinations(range(len(word)), 2):
            bits = self.tests(old, a, b)
            expected = self.scan(word[a + 1:b])
            if self.single:
                assert bits == tuple(len(set(expected)) < r for r in self.thresholds)
            else:
                ranks = [len(set(self.scan(word[a + 1:p]))) for p in range(a + 1, b + 1)]
                assert bits == tuple(t < len(set(ranks)) for t in range(1, len(self.ranks)))
            assert self.maps[self.recover(old[a], old[b], bits)] == expected


def replay(d, letters, limit, forbidden=None, stress=False):
    alphabet = "." + "".join(letters)
    results = []
    for single in (False, True):
        prog = Program(d, single)
        moves = {c: prog.index[f] for c, f in letters.items()}
        moves["."] = prog.identity
        words = edits = intervals = 0

        def encode(s):
            return tuple(moves[c] for c in s)

        def check_answer(s, answer):
            assert prog.maps[answer] == prog.scan(encode(s))
            if forbidden:
                assert (prog.maps[answer][0] != d - 1) == (forbidden not in s.replace(".", ""))

        for n in range(limit + 1):
            # Keep a reachable physical code for each word. Changing one more
            # initial blank reaches each nonempty word from an earlier word.
            states = {"." * n: [prog.empty] * n}
            strings = ["".join(t) for t in product(alphabet, repeat=n)]
            refs = {s: prog.oracle(encode(s)) for s in strings}
            check_answer("." * n, prog.identity)
            for s in strings:
                old = tuple(map(prog.decode, states[s]))
                assert old == refs[s]
                prog.check_intervals(encode(s), old)
                words += 1
                intervals += n * (n - 1) // 2
                for i in range(n):
                    for c in alphabet:
                        new = s[:i] + c + s[i + 1:]
                        codes, answer = prog.transition(old, i, moves[c])
                        check_answer(new, answer)
                        assert tuple(map(prog.decode, codes)) == refs[new], (s, i, c, single)
                        states.setdefault(new, codes)
                        edits += 1

        if stress:
            s = "." * 12
            codes = [prog.empty] * len(s)
            rng = Random(263)
            actions = []
            for target in ("c" * 12, "d" * 12, ".cacac.ac.ac", ".d.aaaab...."):
                actions.extend(enumerate(target))
            actions.extend((rng.randrange(len(s)), rng.choice(alphabet)) for _ in range(96))
            for i, c in actions:
                old = tuple(map(prog.decode, codes))
                s = s[:i] + c + s[i + 1:]
                codes, answer = prog.transition(old, i, moves[c])
                check_answer(s, answer)
                actual = tuple(map(prog.decode, codes))
                assert actual == prog.oracle(encode(s))
                prog.check_intervals(encode(s), actual)
        results.append((words, edits, intervals))
    assert results[0] == results[1]
    print(f"d={d} n<={limit} alphabet={alphabet} both encodings, words/edits/intervals={results[0]}")
    if stress:
        print(f"d={d} n=12 both encodings, extra edits={len(actions)}")


def controls():
    # At slot 1 in "aaa" both markers hold, yet the open interval (0,2)
    # sees one drop, not two. Separate unordered tests would be unsound.
    prog = Program(3, False)
    a = prog.index[(1, 2, 2)]
    old = prog.oracle((a, a, a))
    assert prog.visited(old[0]) == [3, 2, 1]
    assert all(prog.marked(old[1], r) for r in (3, 2))
    assert prog.tuple_tests(old, 0, 2) == (True, False)

    # In ".c" with c a reset, change the blank to c. The old failure
    # coincides with the first tail-only failure. Counting this tie as
    # edit-dependent would predict no change in the number of marks.
    prog = Program(2, True)
    c = prog.index[(0, 0)]
    old = prog.oracle((prog.identity, c))
    new = prog.oracle((c, c))
    assert prog.before_tail(old[0], 2, prog.identity, c) == 0
    assert prog.before_tail(old[0], 2, c, c) == 1
    assert old[1].counts == (1,) and new[1].counts == (2,)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    controls()
    replay(1, {"e": (0,)}, 3)
    replay(2, dict(zip("abcd", product(range(2), repeat=2))), 4)
    replay(3, {"a": (1, 2, 2), "b": (0, 0, 2)}, 5, "aa")
    replay(4, {"a": (1, 1, 3, 3), "b": (0, 2, 0, 3)}, 4, "aba")
    replay(4, {"a": (1, 2, 3, 0), "b": (1, 0, 2, 3),
               "c": (0, 1, 2, 2), "d": (0, 0, 0, 0)}, 3, stress=True)
