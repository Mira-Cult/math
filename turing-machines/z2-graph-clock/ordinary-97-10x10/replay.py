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
    assert ticks >= 79
    physical, logical = table('palette97.raw'), table('logical-reference.raw')
    assert len(physical) == 97
    assert {(q, x) for q in range(10) for x in range(10)} - physical.keys() == {(0, 7), (3, 6), (7, 9)}
    assert [k for k, v in physical.items() if v[3]] == [(0, 9)]
    assert physical[0, 9] == (9, 1, 3, True)
    p, g = Run(physical), Run(logical)
    p.advance(27)
    g.advance(83)
    assert (p.q, p.h, p.tape, p.marks) == (1, 1, {-1: 9, 0: 9, 1: 6, 2: 2}, [])
    assert (g.q, g.h, g.tape, g.marks) == (111, 1, {-1: 7, 0: 7, 1: 1, 2: 9}, [])
    while p.t < ticks:
        assert p.step() == g.step() and p.h == g.h
        if p.t == 79:
            assert (p.q, p.h) == (9, 9)
            assert p.tape == dict(enumerate([9, 9, 6, 8, 8, 9, 6, 6, 8, 8], -1))
    if ticks >= 1490:
        assert p.marks[:2] == [(29, 0, -1, 9), (1487, 0, -1, 9)]
    if ticks >= 5_317_668:
        assert len(p.used) == 97
    blocked = Run({k: v for k, v in physical.items() if k != (3, 0)})
    blocked.advance(7)
    try:
        blocked.step()
    except KeyError:
        pass
    else:
        raise ValueError("deleting the startup arm did not block")
    bad_rows = dict(physical)
    bad_rows[3, 0] = (*physical[3, 0][:3], True)
    bad = Run(bad_rows)
    bad.advance(27)
    assert (bad.q, bad.h, bad.tape) == (1, 1, {-1: 9, 0: 9, 1: 6, 2: 2})
    assert bad.marks == [(7, 3, 3, 0)]
    print("paid prefix", ticks, "arms seen", len(p.used), "marked rows", p.marks)


if __name__ == '__main__':
    main()
