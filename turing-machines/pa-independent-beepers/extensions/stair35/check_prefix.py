"""Check the exact visible 1,913-step prefix lower bound."""
from replay import STEP as step, load_table

table = load_table()

def trace_of(n):
    x = y = q = 0
    tape = {}
    for _ in range(n):
        k = x, y
        read = tape.get(k, 0)
        action = table.get((q, read))
        if action is None:
            yield read, None
            return
        w, d, q, mark = action
        yield read, (w, d, mark)
        if w:
            tape[k] = w
        else:
            tape.pop(k, None)
        dx, dy = step[d]
        x, y = x + dx, y + dy

trace = list(trace_of(1913))
assert len(trace) == 1913
cliques = ((0,1,3,7,16,67,18), (15,61,17,58,63,1901,213),
           (20,29,30,228,388,223), (2,21), (5,8,9,14,60,278),
           (11,59,65), (66,), (4,6))

def conflicts(a, b, depth=12):
    for j in range(depth):
        read1, act1 = trace[a+j]
        read2, act2 = trace[b+j]
        if read1 != read2:
            return False
        if act1 != act2:
            return True
    return False

pairs = 0
for ink, clique in enumerate(cliques):
    assert all(trace[t][0] == ink for t in clique)
    for i, a in enumerate(clique):
        for b in clique[:i]:
            assert conflicts(a, b), (ink, a, b)
            pairs += 1
assert [len(c) for c in cliques] == [7,7,6,2,6,3,1,2]

def expect(at, reads, writes, d):
    assert trace[at] == (reads, (writes, d, False)), at

expect(66,6,1,"N")
expect(83,6,1,"N")
expect(159,0,0,"E")
expect(215,0,0,"E")
for i in (16,67,160):
    expect(i,0,0,"S")
expect(84,1,6,"S")
expect(216,1,1,"S")
blank_effects = [trace[i][1] for i in cliques[0]]
assert blank_effects.count((0,"E",False)) == 1
assert blank_effects.count((0,"S",False)) == 2
assert conflicts(16,67,2) and conflicts(16,160,2)
assert all(trace[i + 1][0] == 1 for i in (16, 67, 160))
assert pairs == 77
print("prefix", len(trace), "conflicting pairs", pairs, "clique quotas", sum(map(len,cliques)), "strict bound", 35)
