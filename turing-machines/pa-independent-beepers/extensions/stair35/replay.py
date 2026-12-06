"""Read the published literal chart, then check its cold and warm cut laws."""
import hashlib
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
TABLE_SHA256 = "688cbd933a42e9ef04947adefa6e6a6bfab881519e9cccdfc5cc8cbc931513ac"
STEP = {"E": (1, 0), "W": (-1, 0), "N": (0, 1), "S": (0, -1)}
ARM = re.compile(r"([0-7])([EWNS])(\d+)")

def load_table():
    raw = (HERE / "table.txt").read_bytes()
    assert hashlib.sha256(raw).hexdigest() == TABLE_SHA256
    assert (HERE / "marked.tsv").read_bytes() == b"state\tread\tlabel\n1\t0\tbeep\n"
    header, *rows = raw.decode("ascii").splitlines()
    assert header == "entry=0" and len(rows) == 12
    table = {}
    for i, row in enumerate(rows):
        q, *cells = row.split()
        assert int(q) == i and len(cells) == 8
        for read, arm in enumerate(cells):
            if arm != "---":
                match = ARM.fullmatch(arm)
                assert match is not None
                w, direction, dst = match.groups()
                assert int(dst) < len(rows)
                table[i, read] = int(w), direction, int(dst), (i, read) == (1, 0)
    assert len(table) == 35 and sum(arm[-1] for arm in table.values()) == 1
    return table

def encode(word, left, y):
    return {(left+i, y+j): (1 if j else 2)
            for i, h in enumerate(word) for j in range(h + 1)}

def decode_slab(tape, y):
    return {p: (2 if glyph == 4 and p[1] == y else glyph)
            for p, glyph in tape.items() if p[1] >= y}

def expected(word):
    if word is None:
        return (0, 1), 1, 0
    j = len(word)
    while j and not word[j - 1]:
        j -= 1
    if not j:
        return tuple(range(len(word) + 2)), 1, len(word) * (len(word) + 1) // 2
    b = j - 1
    while b and word[b - 1] >= word[j - 1]:
        b -= 1
    shortened = word[:j-1] + (word[j - 1] - 1,)
    period = shortened[b:]
    append = tuple(period[i % len(period)] for i in range(len(word) - j + 1))
    return shortened + append, 0, sum(append)

def run_cut(table, tape, head, seen):
    tape = tape.copy()
    x, y = head
    floor = y
    q = 0
    events = []
    pulses = 0
    for tick in range(2_000_000):
        p = x, y
        key = q, tape.get(p, 0)
        if tick and key == (0, 0):
            return tick, (x, y), tape, events, pulses
        seen.add(key)
        w, d, q, mark = table[key]
        if w:
            tape[p] = w
        else:
            tape.pop(p, None)
        if mark:
            events.append(tick)
        if key == (9, 4):
            pulses += 1
        dx, dy = STEP[d]
        x += dx
        y += dy
        assert y >= floor
    raise AssertionError("finite test exceeded its local step budget")

def smooth_words(prefix=(), remaining=9):
    if remaining:
        for h in range((prefix[-1] if prefix else 0) + 2):
            word = prefix + (h,)
            yield word
            yield from smooth_words(word, remaining - 1)

def main():
    table = load_table()
    tape = {}
    head = 0, 0
    left = elapsed = 0
    word = None
    seen = set()
    marks = []
    for j in range(1001):
        out, is_restart, want_pulses = expected(word)
        ticks, head, tape, local_marks, pulses = run_cut(table, tape, head, seen)
        left -= is_restart
        assert head == (j + 1, 0)
        assert decode_slab(tape, 0) == encode(out, left, 0)
        assert (len(local_marks), pulses) == (is_restart, want_pulses)
        marks.extend(elapsed + tick for tick in local_marks)
        elapsed += ticks
        word = out
    assert (elapsed, head, marks, seen) == (1634985, (1001, 0), [1, 36], set(table))
    print("Blank: 1001 cuts; 1634985 steps; head (1001, 0); marks 1, 36; all 35 arms.")

    cases = 0
    for i, word in enumerate(smooth_words()):
        left, floor = -3, 6
        tape = encode(word, left, floor)
        if i % 2:
            for j in range(0, len(word), 3):
                tape[left+j, floor] = 4
        stale = {(j, floor-1): 1 + ((i+j) % 7) for j in range(-12, 30)}
        expected_word, is_restart, want_pulses = expected(word)
        head = left + len(word), floor
        _, final_head, after, local_marks, pulses = run_cut(table, tape | stale, head, set())
        assert final_head == (head[0] + 1, floor)
        assert decode_slab(after, floor) == encode(expected_word, left - is_restart, floor)
        assert (len(local_marks), pulses) == (is_restart, want_pulses)
        assert all(after[p] == glyph for p, glyph in stale.items())
        cases += 1
    assert cases == 23712
    print("Warm: 23712 smooth words through width 9, with dormant-ink and below-floor controls.")

if __name__ == "__main__":
    main()
