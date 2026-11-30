#!/usr/bin/env python3
"""Render literal public transition tables to deterministic, self-contained SVGs."""
import argparse
import csv
from hashlib import sha256
from html import escape
from itertools import islice
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
DIRECTORY = ROOT / "atlas"
NS = "http://www.w3.org/2000/svg"
FORMATS = {"bit-events-v1": ("bits", 6), "beeper-events-v1": ("flag", 6),
           "beeper-v1": ("entry-or-exit", 5)}
MARKS = {"HALT": "#8b3c13", "BEEP": "#871754", "BIT0": "#006658",
         "BIT1": "#871754", "FLAG": "#5e447a", "STATE": "#304b71"}
TINT = {"HALT": "#fff0d9", "BEEP": "#ffeef5", "BIT0": "#e2f4ed",
        "BIT1": "#ffeef5", "FLAG": "#f3eefb", "STATE": "#e9f1fd"}

# Shapes identify event kinds independently of color.
SHAPES = {
    "HALT": "M-4,-4H4V4H-4Z",
    "BEEP": "M0,-5L5,0L0,5L-5,0Z",
    "BIT0": "M0,-5L5,0L0,5L-5,0Z",
    "BIT1": "M0,-5L5,4H-5Z",
    "FLAG": "M-5,-4H4V1L-5,4Z",
    "STATE": "M-4,-4H4V4H-4Z",
}
EVENT_ORDER = ("HALT", "BEEP", "BIT0", "BIT1", "FLAG", "STATE")


def need(condition, message):
    if not condition:
        raise ValueError(message)


def read_pinned(rel, digest):
    data = (ROOT / rel).read_bytes()
    need(sha256(data).hexdigest() == digest, f"source hash changed: {rel}")
    return data.decode("utf-8")


def parse_source(text, spec, sidecar=None):
    """Return source-order states, initialization, and all 2N exact arms."""
    lines = text.splitlines()
    rows, marked, meta = {}, {}, {}
    observer = spec["observer"]

    def arm(q, r, w, d, dest, event=None):
        need((q, r) not in rows and r in "01" and w in "01" and d in "LR",
             f"invalid/duplicate transition {q}/{r}")
        rows[q, r] = (w, d, dest)
        if observer == "bits":
            need(event in {"-", "0", "1"}, "invalid output bit")
            if event != "-":
                marked[q, r] = "BIT" + event
        elif observer in {"flag", "flag-only"}:
            need(event in {"0", "1"}, "invalid event flag")
            if event == "1":
                marked[q, r] = "BEEP" if observer == "flag" else "FLAG"
        elif observer == "halt" and dest == "Z":
            marked[q, r] = "HALT"
        elif observer == "enter:" + dest or observer == "exit:" + q:
            marked[q, r] = "BEEP"
        elif observer == "state:" + q:
            marked[q, r] = "STATE"

    if spec["syntax"] == "packed":
        need(len(lines) == 1, "expected one packed row")
        states = [chr(65+i) for i in range(spec["states"])]
        packs = lines[0].split("_")
        need(len(packs) == len(states), "packed state count")
        for q, pair in zip(states, packs):
            need(re.fullmatch(r"(?:[01][LR][A-Z]){2}", pair), "packed arm syntax")
            for r, i in zip("01", (0, 3)):
                arm(q, r, *pair[i:i+3])
        meta.update(start="A", blank="0", head="0")
    elif spec["syntax"] == "paired":
        need(re.fullmatch(r"entry=\d+", lines[0]), "missing entry state")
        meta.update(start=lines[0][6:], blank="0", head="0")
        states = [str(i) for i in range(spec["states"])]
        for line in lines[1:]:
            q, *pair = line.split()
            need(len(pair) == 2, "paired row arity")
            for r, cell in zip("01", pair):
                m = re.fullmatch(r"([01])([LR])(\d+)", cell)
                need(m is not None, f"invalid paired arm {cell}")
                arm(q, r, *m.groups())
        if observer == "sidecar":
            fields = csv.DictReader(sidecar.splitlines(), delimiter="\t")
            need(fields.fieldnames == ["state", "read", "label"], "bad event header")
            for rec in fields:
                key = rec["state"], rec["read"]
                need(key in rows and key not in marked and rec["label"] == "beep",
                     "unknown, duplicate, or invalid sidecar event")
                marked[key] = "BEEP"
    elif spec["syntax"] == "marked-q":
        entries = [line for line in lines if line.strip()]
        start = re.fullmatch(r"entry (q[0-9]+)", entries[0])
        mark = re.fullmatch(r"mark (q[0-9]+) ([01])", entries[1])
        need(start is not None and mark is not None and observer == "literal-arm",
             "bad literal entry/mark header")
        states = [f"q{i}" for i in range(spec["states"])]
        meta.update(start=start[1], blank="0", head="0")
        for line in entries[2:]:
            m = re.fullmatch(r"(q[0-9]+) ([01])([LR])(q[0-9]+) ([01])([LR])(q[0-9]+)", line)
            need(m is not None, "bad literal q-table row")
            arm(m[1], "0", m[2], m[3], m[4])
            arm(m[1], "1", m[5], m[6], m[7])
        need(mark.groups() in rows, "marked arm is absent")
        marked[mark.groups()] = "BEEP"
    elif spec["syntax"] == "rows":
        states = [str(i) for i in range(spec["states"])]
        for line in lines:
            if line.startswith("#! "):
                k, v = line[3:].split()
                need(k not in meta, f"duplicate metadata {k}")
                meta[k] = v
            elif line.strip() and not line.startswith("#"):
                need(meta.get("format") in FORMATS, "unrecognized/missing source format")
                kind, arity = FORMATS[meta["format"]]
                cells = line.split()
                need(len(cells) == arity, "literal arm arity")
                need(kind == observer or (kind, observer) == ("flag", "flag-only") or
                     kind == "entry-or-exit" and observer in
                     {mode+meta.get("beep", "") for mode in ("enter:", "exit:", "state:")},
                     "observer does not match source format")
                arm(*cells)
        wanted = {"format", "states", "start", "blank", "head"}
        if meta.get("format") == "beeper-v1":
            wanted.add("beep")
        need(set(meta) == wanted and int(meta["states"]) == len(states), "bad state metadata")
    else:
        raise ValueError("unrecognized input syntax")

    need(set(rows) == {(q, r) for q in states for r in "01"}, "incomplete or extra transition")
    allowed = set(states) | ({"Z"} if observer == "halt" else set())
    need(all(t[2] in allowed for t in rows.values()), "target outside permitted states")
    need(meta["start"] in states and meta["blank"] in "01", "invalid initialization")
    int(meta["head"])
    need(bool(marked), "observer has no matching arms")
    return states, meta, rows, marked


def load(spec):
    data = read_pinned(spec["source"], spec["sha256"])
    for alias in spec["aliases"]:
        read_pinned(alias, spec["sha256"])
    side = read_pinned(spec["sidecar"], spec["sidecar_sha256"]) if "sidecar" in spec else None
    return parse_source(data, spec, side)


def render(spec, machine, preview=False):
    states, meta, rows, marks = machine

    def display_state(state):
        # The diagram uses numbers, but source state IDs remain in the SVG data.
        return state[1:] if spec["syntax"] == "marked-q" else state
    # A destination-based observer can be shown by its designated state
    # without displaying its matching arms as separately marked transitions.
    designated = spec.get("highlight_state")
    if designated is not None:
        need(designated in states and spec["observer"] == "enter:" + designated,
             "state badge must match the designated entry observer")
        marks = {}
    # Full atlases are zoomable; the companion preview keeps highlights readable inline.
    if preview:
        highlights = [designated] if designated is not None else [q for q, _ in marks]
        shown = list(dict.fromkeys([meta["start"], *highlights]))
        columns, block_w, row_h, pad, top, header = 1, 558, 31, 28, 167, 53
        chunks = [shown]
    else:
        columns = 6 if len(states) >= 180 else min(4, max(1, (len(states)+11)//12))
        per_column = (len(states)+columns-1)//columns
        chunks = [states[i:i+per_column] for i in range(0, len(states), per_column)]
        block_w, row_h, pad, top, header = 344, 24, 24, 151, 48
    width = 2*pad + len(chunks)*block_w + 14*(len(chunks)-1)
    if not preview:
        width = max(660, width)
    largest = max(map(len, chunks))
    groups = {kind: [arm for arm in rows if marks.get(arm) == kind]
              for kind in EVENT_ORDER}
    keys = [(kind, arms) for kind, arms in groups.items() if arms]
    if designated is not None:
        keys = [("BEEP", [])]
    table_bottom = top+header+largest*row_h
    height = table_bottom + 86 + 22*len(keys)
    title = f"{spec['title']} · {len(states)} states"
    legend = "Event symbols describe the observer, not tape writes."
    initial = "Encoded positive input" if spec["id"] == "collatz12" else "All-zero start tape"
    brief = "Selected rows: initial state and all event states." if preview else f"Full table: {2*len(states)} arms; source SHA-256 {spec['sha256'][:16]}…"
    if designated is not None:
        legend = f"Highlighted state {designated} is the beep state. A beep occurs on entry."
        if preview:
            brief = "Selected rows: initial state and designated beep state."
    if spec["role"] == "pipeline":
        legend = "Event symbols describe source annotations only."
    if "Z" in {t[2] for t in rows.values()}:
        legend = "Z is a halt target, not a counted state."
    svg = [
        f'<svg xmlns="{NS}" width="{width}" height="{height}" viewBox="0 0 {width} {height}" role="img" aria-labelledby="title desc">',
        f'<title id="title">{escape(title)}{" preview" if preview else " transition atlas"}</title>',
        f'<desc id="desc">{escape(spec["summary"]+" "+initial+". "+brief+" White square is tape symbol 0; black square is tape symbol 1. "+legend)}</desc>',
        f'<rect width="{width}" height="{height}" fill="#f2f6f5"/>',
        '<style>text{font-family:monospace;fill:#182537} .heading{font-family:sans-serif;font-weight:bold}.muted{fill:#41566a}.badge{font-weight:bold}</style>',
    ]

    def txt(x, y, value, size=14, css="", anchor="start"):
        svg.append(f'<text x="{x}" y="{y}" font-size="{size}" class="{css}" text-anchor="{anchor}">{escape(str(value))}</text>')

    def tape_symbol(x, y, bit, use, size=12):
        fill = "#ffffff" if bit == "0" else "#000000"
        svg.append(f'<rect data-tape-symbol="{bit}" data-symbol-use="{use}" '
                   f'x="{x-size//2}" y="{y-size//2}" width="{size}" height="{size}" '
                   f'fill="{fill}" stroke="#293747" stroke-width="1.25" '
                   f'role="img" aria-label="{use.capitalize()} symbol {bit}">'
                   f'<title>{use.capitalize()} symbol {bit}</title></rect>')

    def marker(x, y, event, legend=False):
        fill = "none" if event == "BIT0" else MARKS[event]
        attr = "data-legend-symbol" if legend else "data-marker"
        svg.append(f'<path {attr}="{event}" d="{SHAPES[event]}" transform="translate({x},{y})" '
                   f'fill="{fill}" stroke="{MARKS[event]}" stroke-width="1.25"/>')

    txt(pad, 29, "TURING MACHINE  /  " + ("READING VIEW" if preview else "TRANSITION ATLAS"), 12, "heading muted")
    txt(pad, 59, title, 24, "heading")
    txt(pad, 85, spec["summary"], 14, "heading muted")
    txt(pad, 107, f"START {display_state(meta['start'])} · HEAD {meta['head']} · {initial}", 13, "muted")
    if designated is not None:
        heading = f"BEEP STATE  /  {designated} (entry)"
    else:
        heading = "MARKED TRANSITIONS  /  " + " · ".join(
            f"{kind} at state {display_state(arms[0][0])}" if len(arms) == 1
            else f"{kind} ×{len(arms)}" for kind, arms in keys)
    txt(pad, 128, heading, 11, "heading muted")
    if preview:
        selected = "Selected rows: start and designated beep state" if designated else "Selected rows: start and all highlighted source states"
        txt(pad, 150, selected, 12, "muted")

    for col, chunk in enumerate(chunks):
        x = pad+col*(block_w+14)
        shoulder = 54
        arm_width = (block_w-shoulder)//2
        y_end = top+header+len(chunk)*row_h
        svg.append(f'<rect x="{x}" y="{top}" width="{block_w}" height="{y_end-top}" rx="5" fill="#fff" stroke="#bdcdd0"/>')
        if not preview:
            label = f"STATES {display_state(chunk[0])}–{display_state(chunk[-1])}" if len(chunk) > 1 else f"STATE {display_state(chunk[0])}"
            txt(x, top-9, label, 11, "heading muted")
        txt(x+shoulder//2, top+30, "STATE", 11, "heading muted", "middle")
        fields = ("WRITE", "MOVE", "NEXT")
        centers = tuple(arm_width*n//100 for n in (26, 53, 80))
        for r in (0, 1):
            xx = x+shoulder+r*arm_width
            center = xx+arm_width//2
            txt(center-12, top+18, "READ", 13, "heading", "middle")
            tape_symbol(center+17, top+13, str(r), "read", 13)
            for dx, label in zip(centers, fields):
                txt(xx+dx, top+37, label, 10, "muted", "middle")
        grid = f'M{x+shoulder},{top}V{y_end}M{x+shoulder+arm_width},{top}V{y_end}'
        for j, q in enumerate(chunk):
            y = top+header+j*row_h
            if j%2:
                svg.append(f'<rect x="{x+1}" y="{y}" width="{block_w-2}" height="{row_h}" fill="#f5f8fa"/>')
            baseline = y+(20 if preview else 16)
            if q == designated:
                svg.append(f'<g data-designated-state="{q}">')
                svg.append(f'<rect x="{x+3}" y="{y+2}" width="{shoulder-6}" height="{row_h-4}" rx="4" fill="{TINT["BEEP"]}" stroke="{MARKS["BEEP"]}"/>')
                svg.append(f'<text x="{x+shoulder//2}" y="{baseline}" class="badge" font-size="14" text-anchor="middle" style="fill:{MARKS["BEEP"]}">{q}</text>')
                svg.append('</g>')
            else:
                start = q == meta["start"]
                if start:
                    svg.append(f'<rect x="{x+5}" y="{y+3}" width="{shoulder-10}" height="{row_h-6}" rx="4" fill="#e2efea"/>')
                txt(x+shoulder//2, baseline, display_state(q), 14, "heading" if start else "muted", "middle")
            for i, r in enumerate("01"):
                w, d, dest = rows[q,r]
                event = marks.get((q,r), "-")
                xx = x+shoulder+i*arm_width
                attrs = dict(state=q, read=r, write=w, move=d, to=dest, event=event)
                svg.append('<g '+ ' '.join(f'data-{k}="{v}"' for k,v in attrs.items())+'>')
                if event != "-":
                    svg.append(f'<rect x="{xx+2}" y="{y+2}" width="{arm_width-4}" height="{row_h-4}" rx="4" fill="{TINT[event]}" stroke="{MARKS[event]}"/>')
                    svg.append(f'<title>{event}: state {display_state(q)} reads {r}</title>')
                    marker(xx+13, baseline-4, event)
                tape_symbol(xx+centers[0], baseline-4, w, "write", 14 if preview else 11)
                for dx, value in zip(centers[1:], (d, display_state(dest))):
                    txt(xx+dx, baseline, value, 15 if preview else 13,
                        "badge" if event != "-" else "", "middle")
                svg.append('</g>')
            grid += f'M{x},{y}H{x+block_w}'
        svg.append(f'<path d="{grid}" stroke="#bdcdd0" fill="none"/>')
    for j, (kind, arms) in enumerate(keys):
        y = table_bottom + 23 + 22*j
        svg.append(f'<g data-legend="{kind}">')
        if designated is not None:
            svg.append(f'<rect x="{pad+3}" y="{y-10}" width="10" height="10" rx="2" '
                       f'fill="{TINT["BEEP"]}" stroke="{MARKS["BEEP"]}"/>')
            details = f"Enter state {designated}"
        else:
            marker(pad+8, y-5, kind, legend=True)
            if len(arms) == 1:
                q, r = arms[0]
                w, d, dest = rows[q, r]
                details = f"State {display_state(q)} reads {r} → write {w}, move {'left' if d == 'L' else 'right'}, enter {display_state(dest)}"
            elif len(arms) <= 6:
                details = ", ".join(f"{display_state(q)}/{r}" for q, r in arms) + " (state/read)"
            else:
                details = f"{len(arms)} marked arms"
        txt(pad+22, y, kind, 12, "heading")
        txt(pad+92, y, details, 12, "muted")
        svg.append('</g>')
    symbol_y = height-53
    txt(pad, symbol_y+4, "TAPE SYMBOLS", 11, "heading muted")
    tape_symbol(pad+100, symbol_y, "0", "key", 12)
    txt(pad+112, symbol_y+4, "0", 12)
    tape_symbol(pad+146, symbol_y, "1", "key", 12)
    txt(pad+158, symbol_y+4, "1", 12)
    txt(pad, height-28, legend, 12, "heading muted")
    txt(pad, height-9, brief, 11, "muted")
    svg.append("</svg>")
    return "\n".join(svg)+"\n"


def registry():
    return json.loads((DIRECTORY / "catalogue.json").read_text())["machines"]


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check", action="store_true", help="compare generated SVG bytes with tracked files")
    opt = cli.parse_args()
    for spec in registry():
        m = load(spec)
        for is_preview, suffix in [(False, ""), (True, "-preview")]:
            if is_preview and spec["role"] == "pipeline":
                continue
            dst = DIRECTORY / f'{spec["id"]}{suffix}.svg'
            data = render(spec, m, preview=is_preview).encode("utf-8")
            if opt.check:
                need(dst.is_file() and dst.read_bytes()==data, f"stale generated file: {dst}")
            else:
                dst.write_bytes(data)
        visible = "1 state highlight" if "highlight_state" in spec else f"{len(m[3])} highlights"
        print(f'{spec["id"]}: {2*len(m[0])} arms; {visible}')


if __name__ == "__main__":
    main()
