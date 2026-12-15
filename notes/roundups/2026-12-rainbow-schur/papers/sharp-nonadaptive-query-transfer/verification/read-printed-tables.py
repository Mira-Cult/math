"""Recompute both four-read identities directly from the two printed LaTeX tables.
No import, fixture or execution of the original verifiers. Standard Python only.
"""
from itertools import combinations
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
path = Path(sys.argv[1] if len(sys.argv) > 1 else "paper.tex")
source = path.read_text(encoding="utf8")
rows = [line.partition(r"\\")[0].strip().split(" & ") for line in source.splitlines()
        if re.match(r"^[0-9]+(,| & )", line)]
primal = [(tuple(map(int, rr.split(","))), int(w), tuple(map(int, co.split(","))))
          for rr, w, co in (r for r in rows if len(r) == 3)]
seeds = [(int(r[i]), int(r[i + 1])) for r in rows if len(r) == 4 for i in (0, 2)]
assert len(primal) == 4 and sum(v[1] for v in primal) == 21
assert len(seeds) == 18 and len(dict(seeds)) == 18 and sum(v[1] for v in seeds) == 308
assert all(0 <= x < 32768 and w > 0 for x, w in seeds)

def label(x):
    a = x & 1
    b = (x >> (1 + a)) & 1
    c = (x >> (3 + 2*a + b)) & 1
    return 2 * ((x >> (7 + 4*a + 2*b + c)) & 1) - 1

def observation(x, probes):
    a, b, c, d = probes
    return ((x >> a) & 1) + 2*((x >> b) & 1) + 4*((x >> c) & 1) + 8*((x >> d) & 1)

# Keep the factor 2 in each row numerator. Use positional orbits split
# into independent selector/data tables, never Gray code updates.
v = [0]*32768
for probes, w, arr in primal:
    assert len(set(probes)) == 4 and all(0 <= i <= 14 for i in probes)
    assert len(arr) == 16 and max(map(abs, arr)) <= w
    flip = observation(0xff << 7, probes)
    for x in range(32768):
        u = observation(x, probes)
        v[x] += arr[u] - arr[u ^ flip]
totals = [0]*32768
law = []
for e in range(128):
    # Reconstruct an image position directly from the root-to-node path.
    def image(i):
        j = h = 0
        for digit in bin(i+1)[3:]:
            b = int(digit)
            j = 2*j + 1 + (b ^ ((e >> h) & 1))
            h = 2*h + 1 + b
        return j
    perm = [image(i) for i in range(15)]
    assert sorted(perm) == list(range(15))
    low = [sum(((x ^ e) >> i & 1) << perm[i] for i in range(7)) for x in range(128)]
    high = [sum(((x >> i) & 1) << perm[7+i] for i in range(8)) for x in range(256)]
    for i, y in enumerate(high):
        for j, z in enumerate(low):
            x = 128*i+j
            assert label(x) == label(y+z)
            totals[x] += v[y+z]
    for x,w in seeds:
        y = high[x >> 7] + low[x & 127]
        z = y ^ (0xff << 7)
        assert label(y) == 1 and label(z) == -1
        law.extend(((y,w),(z,-w)))
assert all(t == 1152*label(i) for i,t in enumerate(totals))
assert sum(abs(w) for _,w in law) == 78848
# Literal, uncompressed weighted atoms: no orbit representatives for query sets.
scores = []
for subset in combinations(range(15),4):
    B = [0]*16
    for x,w in law:
        B[observation(x, subset)] += w
    scores.append(sum(map(abs,B)))
assert (len(scores),max(scores),scores.count(max(scores))) == (1365,16896,112)
assert 1152*14 == 2*21*128*3 and 16896*14 == 78848*3
print("Direct TeX extraction:",len(primal),"rows,",len(seeds),"seeds")
print("32768 x 128 address permutations and primal identity OK; doubled signed sums +/-1152")
print("1365 literal sets x",len(law),"raw dual atoms; 112 tight, maximum 16896/78848 = 3/14")
