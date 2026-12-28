"""Finite census for first threshold births (standard-library Python)."""
from array import array

M = 18
N = 1 << M
rows = [None] * N
for a in range(N - 1, 0, -1):
    fundamental = array("I", [0])
    y = (a + 1) % N
    while y:
        assert y > a
        fundamental.append(y)
        r = rows[y]
        y = r[(a + 1) % len(r)]
    rows[a] = fundamental

def app(a, b):
    return b % N if a == 0 else rows[a][b % len(rows[a])]

def rank(a, i):
    y = app(a, 1 << i)
    return (y & -y).bit_length() - 1 if y else M

assert sum(len(r) for r in rows[1:]) == 8041277
for j in range(6, 18):
    holes = [a for a in range(1 << j) if rank(a, 4) < j < rank(a, 5)]
    assert holes == ([] if j < 17 else [14]), (j, holes)
    print(j, holes)
assert not [a for a in range(16) if rank(a, 2) < 4 < rank(a, 3)]
assert rank(app(2, 1), 1) == 3
assert rank(app(2, 3), 1) == 5
data = [(14, 2, 240), (14, 16, 196608), (15, 1, 16),
        (15, 2, 32), (14, 15, 65535), (65535, 2, 131072)]
for a, b, c in data:
    assert app(a, b) == c, (a, b)
print("Rows:", sum(len(r) for r in rows[1:]))
print("Visible witness entries:", data)
print("PASS; no direct saturated threshold sign is inferred by these tests.")
