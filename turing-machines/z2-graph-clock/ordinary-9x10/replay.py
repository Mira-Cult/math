#!/usr/bin/env python3
"""Check exact blank prefixes; not a termination prover."""
from pathlib import Path
import argparse

ROOT = Path(__file__).resolve().parent


def table(name):
    rows = {}
    for line in (ROOT / name).read_text().splitlines():
        q, r, w, d, dest, evt = line.split()
        key = int(q), int(r)
        if key in rows or d not in ('1', '-1') or evt not in ('PRE', '-'):
            raise ValueError(line)
        rows[key] = int(w), int(d), int(dest), evt == 'PRE'
    return rows


class Run:
    def __init__(self, rows):
        self.rows, self.tape = rows, {}
        self.q = self.h = self.t = 0
        self.marks, self.used = [], set()

    def step(self):
        q, h = self.q, self.h
        key = q, self.tape.get(h, 0)
        self.used.add(key)
        w, d, z, mark = self.rows[key]
        if w:
            self.tape[h] = w
        else:
            self.tape.pop(h, None)
        if mark:
            self.marks.append((self.t, q, h, key[1]))
        self.t += 1
        self.q, self.h = z, h+d
        return mark

    def advance(self, n):
        while self.t < n:
            self.step()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--ticks', type=int, default=5_317_668)
    ticks = cli.parse_args().ticks


    assert ticks >= 83
    physical, logical = table("palette82.raw"), table("logical-reference.raw")
    assert len(physical) == 82
    assert [k for k, v in physical.items() if v[3]] == [(0, 7)]
    assert physical[0, 7] == (7, 1, 8, True)
    p, g = Run(physical), Run(logical)
    p.advance(31)
    g.advance(83)
    g.used.clear()
    assert (p.q, p.h, p.tape, p.marks) == (2, 3, dict(enumerate([7,3,2,7,7,3,9], -2)), [])
    assert (g.q, g.h, g.tape, g.marks) == (111, 1, dict(enumerate([7,7,1,9], -1)), [])
    while p.t < ticks:
        assert p.step() == g.step() and p.h == g.h+2 and p.h >= 1
        if p.t == 83:
            assert (p.q, p.h, p.tape) == (1, 11, dict(enumerate([7,3,2,7,7,3,2,2,7,3,3,2,2], -2)))
    assert [p.tape.get(i,0) for i in range(-2,1)] == [7,3,2]
    if ticks > 1301:
        assert p.marks[:2] == [(33,0,1,7),(1301,0,1,7)]
    if ticks >= 5_317_668:
        assert len(p.used) == 82 and len(g.used) == 113
    print("paid prefix", ticks, "arms seen", len(p.used), "first marks", p.marks[:2])


if __name__ == '__main__':
    main()
