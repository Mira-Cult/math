"""Finite checks for the six-point, six-face conditional template.

This checks only incidence combinatorics. It does not test the rank-layer limit.
"""

from collections import defaultdict
from itertools import product


FACES = ((0, 2, 1), (0, 5, 4, 2), (0, 1, 5),
         (1, 2, 3), (1, 3, 4, 5), (2, 4, 3))
N = 6


def edge(a, b):
    return tuple(sorted((a, b)))


occurrences = defaultdict(list)
incidences = set()
corner_edges = {}
for j, face in enumerate(FACES):
    for k, v in enumerate(face):
        prev_v, next_v = face[k - 1], face[(k + 1) % len(face)]
        es = (edge(prev_v, v), edge(v, next_v))
        corner_edges[(v, j)] = es
        incidences.add((v, j))
        occurrences[es[1]].append(j)

assert len(occurrences) == 10
assert all(len(fs) == 2 and fs[0] != fs[1] for fs in occurrences.values())
assert len({tuple(sorted(fs)) for fs in occurrences.values()}) == 10
U = {e: {(v, j) for j in fs for v in e} for e, fs in occurrences.items()}
M = {k: U[es[0]] | U[es[1]] for k, es in corner_edges.items()}
assert len(incidences) == 20
assert all(len(U[es[0]] & U[es[1]]) == 1 for es in corner_edges.values())
assert all(set.intersection(*(M[k] for k in U[e])) == U[e] for e in U)

neighbors = [set() for _ in range(12)]
for v, j in incidences:
    neighbors[v].add(6 + j)
    neighbors[6 + j].add(v)

colors = [0] * 6 + [1] * 6
rounds = 0
while True:
    keys = [(colors[v], tuple(sorted(colors[w] for w in neighbors[v])))
            for v in range(12)]
    names = {}
    fresh = [names.setdefault(key, len(names)) for key in keys]
    if fresh == colors:
        break
    colors = fresh
    rounds += 1

classes = defaultdict(list)
for v, c in enumerate(colors):
    classes[c].append(v)
assert sorted(map(tuple, classes.values())) == sorted(
    ((0, 3), (1, 2), (4, 5), (6, 9), (7, 10), (8, 11))
)

choices = [classes[colors[v]] for v in range(12)]
endomorphisms = []
for image in product(*choices):
    if all(image[6 + j] in neighbors[image[v]] for v, j in incidences):
        endomorphisms.append(image)

identity = tuple(range(12))
reversal = (3, 2, 1, 0, 5, 4, 9, 10, 11, 6, 7, 8)
assert endomorphisms == [identity, reversal]
assert {edge(reversal[v], reversal[w]) for v, w in occurrences} == set(occurrences)
assert all({reversal[6 + j] - 6 for j in occurrences[e]}
           == set(occurrences[edge(reversal[e[0]], reversal[e[1]])])
           for e in occurrences)

dual = (8, 7, 10, 11, 9, 6, 5, 1, 0, 4, 2, 3)
assert all(dual[dual[v]] == v for v in range(12))
assert all(dual[6 + j] in neighbors[dual[v]] for v, j in incidences)

face_graph = {j: set() for j in range(6)}
for j, k in occurrences.values():
    face_graph[j].add(k)
    face_graph[k].add(j)
seen = {0}
frontier = [0]
while frontier:
    j = frontier.pop()
    for k in face_graph[j] - seen:
        seen.add(k)
        frontier.append(k)
assert len(seen) == 6

print("vertices=12 incidences=20 boundary_edges=10")
print("WL rounds=", rounds, "stable cells=", list(classes.values()))
print("stable-color-preserving endomorphisms=", len(endomorphisms))
print("endomorphisms=", endomorphisms)
print("dual involution=", dual)
print("support identity and face-dual connectivity: PASS")
