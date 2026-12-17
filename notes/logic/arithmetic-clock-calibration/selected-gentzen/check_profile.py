#!/usr/bin/env python3
"""Check the supplied selected-reduction arithmetic profile, not proof extraction."""

from collections import Counter
from itertools import combinations
import json
from pathlib import Path

K = 13


def require(condition, message):
    if not condition:
        raise ValueError(message)


def change(x, y):
    return tuple(a - b for a, b in zip(x, y))


def stable(poly):
    a, b, c = poly
    if c:
        return abs(c) * (1 << K) > abs(a) + K * abs(b)
    if b:
        return abs(b) * K > abs(a)
    return True


def val(poly, s):
    a, b, c = poly
    return a + b * s + c * (1 << s)


def load_profile(path):
    data = json.loads(path.read_text(encoding="utf-8"))
    fields = []
    for grade, work in data["dict"]:
        a, b = (None if x is None else int(x) for x in grade)
        require(a is not None or b is not None, "missing grade")
        fields.append((tuple(x for x in ((a, 0, 0) if a is not None else None,
                                       (b, 4, 0) if b is not None else None)
                             if x is not None),
                       tuple(map(int, work))))
    rows = data["table"]
    require(len(fields) == 197 and len(rows) == 231, "unexpected table size")
    return fields, rows


def key(profile, s):
    degree, work = profile
    return max(val(p, s) for p in degree), val(work, s)


def delta(keys, row):
    out = Counter()
    for ref in row:
        out[keys[abs(ref)-1]] += 1 if ref > 0 else -1
    return {k: c for k, c in out.items() if c}


def verify(fields, rows):
    zero = (0, 0, 0)
    finite = 0
    for i, row in enumerate(rows):
        require(row and all(isinstance(ref, int) and 1 <= abs(ref) <= len(fields)
                            for ref in row), f"bad reference at edge {i}")
        profiles = [fields[j-1] for j in sorted(set(map(abs, row)))]
        degree = sorted({p for ds, _ in profiles for p in ds} | {zero})
        work = sorted({w for _, w in profiles} | {zero})
        for polynomials in (degree, work):
            require(all(stable(change(x, y)) for x, y in combinations(polynomials, 2)),
                    f"tail comparison not certified at edge {i}")
        for s in range(1, K+1):
            keys = [key(p, s) for p in fields]
            require(all(g >= 0 and m >= 0 for g, m in keys), f"negative key at sort {s}")
            d = delta(keys, row)
            require(d and d[max(d)] > 0, f"not strict at edge {i}, sort {s}")
            finite += 1

    # The reserves with the same printed key need different provenance. In
    # these three rows dropping one occurrence is numerically detectable.
    keys = [key(p, 1) for p in fields]
    for i in (26, 27, 28):
        row = rows[i].copy()
        d = delta(keys, row)
        require(max(d) is not None and 29 in row, f"missing control occurrence at {i}")
        row.remove(29)
        d = delta(keys, row)
        require(d and d[max(d)] < 0, f"underfunded control did not fail at {i}")
    return finite


if __name__ == "__main__":
    fields, rows = load_profile(Path(__file__).with_name("rank-profile.json"))
    checked = verify(fields, rows)
    print(f"{len(rows)} signed comparisons: {checked} finite checks and stable tails; "
          "three underfunded controls rejected")
