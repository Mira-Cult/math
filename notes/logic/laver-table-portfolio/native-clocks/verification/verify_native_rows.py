#!/usr/bin/env python3
"""Finite backward Laver row checks used in the native-clock proof.
This is a finite evaluator, not a proof of the all-width geometric law.
"""
def rows_at(width):
    size = 1 << width
    rows = [None] * size
    for a in range(1, size):
        v = a - 1
        backward = []
        while v:
            assert v < a
            backward.append(v)
            w = rows[v][(a - 1) % len(rows[v])]
            assert w < v
            v = w
        rows[a] = tuple([0] + backward[::-1])
    return rows

def app(rows, a, b):
    return b % len(rows) if a == 0 else rows[a][b % len(rows[a])]

a7 = rows_at(7)
a9 = rows_at(9)
assert a7[126] == (0,1,4,13,16,49,52,61,64,65,68,77,80,113,116,125)
assert a9[511] == (0,2,4,14,16,242,244,254,256,258,260,270,272,498,500,510)
assert app(a7, 126, 8) == 64
assert [app(a9, 511, q) for q in (2, 4, 8)] == [4, 16, 256]
assert rows_at(3)[7] == (0, 2, 4, 6)
print("Square and generator rows: exact entries PASS")
for r in (3, 5, 7, 9, 11):
    rows = rows_at(r + 2)
    a = 1 + 7 * (1 << (r - 1))
    assert rows[a] == tuple(q << (r - 1) for q in range(8))
    print("deposit", r, a, rows[a])
for m in range(2, 14):
    rows = rows_at(m)
    p = len(rows[-1])
    assert p >= 2 and p & (p - 1) == 0
    e = p.bit_length() - 1
    assert (1 << (e - 1)) + 1 <= m
print("Marked geometric law finite sample widths 2..13 PASS")
