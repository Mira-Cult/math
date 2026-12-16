"""Additional checks for Sections 3 and 6. Run from the replay directory."""
from collections import Counter
import json
import sys
from endpoint_rack_gap import load, q, marks, dot, sub
from verify_rack_angle import chartrows
from verify_residual_masks import cover_roots

if sys.flags.optimize:
    raise RuntimeError("Keep assertions enabled")


def read(name):
    with open(name + '.json') as stream:
        return json.load(stream)


spec = read('stabs18-endpoint-window')
_, tiles, u = load()
for i, (tilt, p) in tiles.items():
    a, b = (u, (-u[1], u[0])) if tilt else ((q(1), q(0)), (q(0), q(1)))
    distances = [max(abs(dot(a, sub(p, m))), abs(dot(b, sub(p, m))))
                 for m in marks(spec)]
    assert distances.count(min(distances)) == 1
    assert distances.index(min(distances)) == (0 if i == 4 else i)
print('PASS six-tilt ownership overlay')

base = read('n18-482-base')
counts = Counter()
incompatible = []
paths = []


def audit(orbit, bands, path):
    lo, hi = [0]*21, [bands]*21
    for i, kind, value in zip(path[::3], path[1::3], path[2::3], strict=True):
        if kind == 4:
            hi[i] = min(hi[i], value)
        if kind == 5:
            lo[i] = max(lo[i], value)
    for i, (a, b) in enumerate(zip(lo, hi)):
        assert a != b
        if a > b:
            incompatible.append((orbit, i, a, b))
    paths.append(orbit)


for orbit, mask in enumerate(chartrows(spec, 18)):
    bands, leaves = base[format(mask, 'x')]
    if orbit in (53, 55):
        name = 'full' if orbit == 53 else 'second'
        for _, _, children in read(name + '-endpoint-mask-cases'):
            for path, _, action in children:
                counts[orbit, action[-1]] += 1
                audit(orbit, 128, path)
    elif orbit in (82, 92, 115):
        occupied = [j for j in range(21) if mask >> j & 1]
        groups = read('residual-' + str(orbit) + '-cases')
        roots = cover_roots(spec, occupied, mask, orbit)
        assert {tuple(p) for p, _ in groups} == set(map(tuple, roots))
        for root, children in groups:
            for path, _, action in children:
                if action == ['empty']:
                    counts[orbit, 'empty'] += 1
                else:
                    assert len(action[1]) == 6 and action[2] == 'faces'
                    counts[orbit, 'paired'] += 1
                audit(orbit, 128, root + path)
    else:
        for path, _, _ in leaves:
            # The ten driver overrides change only controls on unsplit roots.
            audit(orbit, bands, path)
assert len(paths) == 428 and incompatible == [(82, 10, 64, 43)]
print('PASS 428 paths, no singleton cuts. Incompatible bounds', incompatible)
print('Action counts for 53, 55, 82, 92, 115', counts)
