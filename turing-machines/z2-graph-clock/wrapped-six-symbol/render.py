#!/usr/bin/env python3
"""Use the standard Atlas table layout for width-two geometric machine wires."""
import hashlib
import json
import sys
import xml.etree.ElementTree as ET
from pathlib import Path
from runpy import run_path

root = Path(__file__).resolve().parent
atlas = run_path(sys.argv[1])
expected = {
    2: (139, 32, "32648d29c6f3801202fb08d5efd4f40d6a25ae8ab489d069dc690611da72f30d",
        "12505ad69fa57601a0ef4f76f08cd00e63f8d8d7fe9c0bcf09897e9a81153e6e"),
}
moves = {(0,-1): "L", (0,1): "R", (1,-1): "D", (1,1): "U"}
for carrier, (paid, controls, wire_sha, names_sha) in expected.items():
    key = f"packed32-{carrier}"
    assert hashlib.sha256((root / f"{key}.rktd").read_bytes()).hexdigest() == wire_sha
    raw = (root / f"{key}.json").read_bytes()
    assert hashlib.sha256(raw).hexdigest() == names_sha
    j = json.loads(raw)
    s = list(map(str, j["states"]))
    g = list(map(str, j["glyphs"]))
    spec = dict(id=key, title="Six-symbol Z₂ beeper", role="machine", syntax="sparse-marked",
                observer="pre0", sha256=wire_sha,
                summary=(f"{paid} defined arms on ℤ × C₂. L/R move along the line; "
                         "U/D move on the cycle, both toggling lanes."))
    rows, marks = {}, {}
    for q,r,w,d,z,e in j["rows"]:
        slot = s[q],g[r]
        assert slot not in rows
        rows[slot] = g[w], moves[tuple(d)], s[z]
        if e is not False:
            assert type(e) is int and e == 0
            marks[slot] = "BEEP"
    assert len(g) == 6 and len(s) == controls and len(rows) == paid
    assert marks == {("36", "1"): "BEEP"} and rows["36","1"][1] in ("L","R")
    svg = atlas["render"](spec, (s, dict(start=s[j["start"]], blank="0", head="0", inks=g), rows, marks))
    tree = ET.fromstring(svg)
    readback = {(x.get("data-state"),x.get("data-read")):
                (x.get("data-write"),x.get("data-move"),x.get("data-to"))
                for x in tree.iter() if x.get("data-state") is not None and x.get("data-read") is not None
                and x.get("data-write") is not None}
    assert readback == rows
    [(m,)] = [(x,) for x in tree.iter() if x.get("data-event") == "BEEP"]
    assert (m.get("data-state"),m.get("data-read")) == ("36","1")
    (root / f"{key}.svg").write_text(svg,encoding="utf-8")
    print(key, paid, controls, len(g), hashlib.sha256(svg.encode()).hexdigest())
