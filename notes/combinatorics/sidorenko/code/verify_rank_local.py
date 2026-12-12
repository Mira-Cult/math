"""Check the elementary edge-subset classification for the five-by-five incidence pattern.

Optional evidence only. No numerical sampling or analytic inequalities.
Run with python3 verify_rank_local.py.
"""

from collections import Counter


def verify():
    edges = [(i, 5 + (i + j) % 5) for i in range(5) for j in (-1, 0, 1)]
    assert len(set(edges)) == 15
    counts = Counter()
    for mask in range(1, 1 << len(edges)):
        graph = [e for k, e in enumerate(edges) if (mask >> k) & 1]
        degree = Counter(v for edge in graph for v in edge)
        if 1 in degree.values():
            continue
        assert set(degree.values()) <= {2, 3}
        m = Counter(tuple(sorted((degree[u], degree[v]))) for u, v in graph)
        c = 15 * m[2, 2] + 7 * m[2, 3] + 4 * m[3, 3]
        v2 = list(degree.values()).count(2)
        assert c == 6 * len(degree) + 4 * v2 + 5 * m[2, 2]
        if len(graph) == 4:
            assert c == 60 and v2 == len(degree) == 4
            counts["squares"] += 1
        elif len(graph) == 15:
            assert c == 60
            counts["full"] += 1
        elif c < 66:
            assert c == 62 and len(graph) == 7 and len(degree) == 6
            left = {u for u, v in graph}
            right = {v for u, v in graph}
            assert len(left) == len(right) == 3
            (a,) = (u for u in left if degree[u] == 3)
            (b,) = (v for v in right if degree[v] == 3)
            assert (a, b) in graph
            matching = [(u, v) for u, v in graph if u != a and v != b]
            assert len(matching) == 2
            assert {u for u, v in matching} == left - {a}
            assert {v for u, v in matching} == right - {b}
            counts["two squares"] += 1
        else:
            counts["cost at least 66"] += 1
    assert counts["squares"] == counts["two squares"] == 5
    assert counts["full"] == 1
    print(dict(counts))


if __name__ == "__main__":
    verify()
