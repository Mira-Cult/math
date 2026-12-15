#!/usr/bin/env python3
"""Check emitted cells against source literals independently of the rendering parser."""
import hashlib
import json
from pathlib import Path
import re
import unittest
from xml.etree import ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
SVG = "{http://www.w3.org/2000/svg}"
CAT = json.loads((ROOT/"atlas/catalogue.json").read_text(encoding="utf-8"))

# Independent explicit highlight oracle, not inferred from the renderer's observer configuration.
EVENTS = {
    "collatz12": ("A", {"L0": "HALT"}),
    "collatz16": ("A", {"O0": "HALT"}),
    "collatz17": ("A", {"O0": "BEEP", "O1": "BEEP"}),
    "buchholz59": ("q0", {"q3/0": "BEEP"}),
    "buchholz60": ("q0", {"q3/0": "BEEP"}),
    "pa26": ("0", {"11/0": "BEEP"}),
    "pa26-state27": ("19", {}),
    "pa27": ("13", {"16/0": "BEEP"}),
    "pa28": ("13", {}),
    "pa236": ("0", {"134/0": "BIT1", "136/0": "BIT1", "137/1": "BIT0", "146/0": "BIT0"}),
    "pnp285": ("0", {"121/1": "BEEP"}),
    "pnp286": ("0", {"122/1": "BEEP"}),
    "npconp266": ("0", {"104/1": "BEEP"}),
    "npconp267": ("0", {"1/0": "BEEP", "1/1": "BEEP"}),
    "npconp284": ("0", {"99/1": "BEEP"}),
    "npconp285": ("0", {"1/0": "BEEP", "1/1": "BEEP"}),
    "pa237": ("0", {"135/0": "BIT1", "137/0": "BIT1", "138/1": "BIT0", "147/0": "BIT0"}),
    "pa804": ("0", {"174/1": "BIT0", "175/1": "BIT1"}),
    "pa926": ("0", {"198/1": "BIT0", "199/1": "BIT1"}),
    "np-vendor269-events": ("0", {"106/1": "FLAG"}),
    "np-vendor270-ingress": ("0", {"107/1": "FLAG"}),
    "np-vendor270-state": ("0", {"1/0": "STATE", "1/1": "STATE"}),
    "np-vendor272-raw": ("0", {"1/0": "STATE", "1/1": "STATE"}),
    "np-vendor267-ingress": ("0", {"105/1": "FLAG"}),
    "np-vendor270-selected-raw": ("0", {"1/0": "STATE", "1/1": "STATE"}),
    "np-vendor277-parent": ("0", {"1/0": "STATE", "1/1": "STATE"}),
    "z2-clock93-13": ("22", {"25/6": "BEEP"}),
    "z2-clock94-12": ("22", {"25/6": "BEEP"}),
}


DESIGNATED_STATE = {"pa26-state27": "26", "pa28": "27"}


def literal(source):
    data = source.read_text(encoding="utf-8")
    if data.startswith("#!"):
        return {(q, r): (w, d, n) for q, r, w, d, n in
                re.findall(r"^(\d+) ([01]) ([01]) ([LR]) (\d+)(?: [-01])?$", data, re.M)}
    if data.startswith("entry q"):
        return {(q, str(r)): re.fullmatch(r"([01])([LR])(q[0-9]+)", t).groups()
                for q, a, b in re.findall(r"^(q[0-9]+) (\w+) (\w+)$", data, re.M)
                for r, t in enumerate((a, b))}
    if data.startswith("entry="):
        return {(q, str(r)): re.fullmatch(r"([01])([LR])(\d+)", t).groups()
                for q, a, b in re.findall(r"^(\d+) (\w+) (\w+)$", data, re.M)
                for r, t in enumerate((a, b))}
    return {(chr(65+i), str(r)): tuple(t)
            for i, packed in enumerate(data.strip().split("_"))
            for r, t in enumerate([packed[:3], packed[3:]])}


class AtlasTest(unittest.TestCase):
    def test_literal_inventory(self):
        seen, hashes = set(), set()
        for spec in CAT["machines"]:
            src = (ROOT/spec["source"]).read_bytes()
            self.assertEqual(hashlib.sha256(src).hexdigest(), spec["sha256"])
            self.assertNotIn(spec["sha256"], hashes)
            hashes.add(spec["sha256"])
            for name in [spec["source"], *spec["aliases"]]:
                self.assertNotIn(name, seen)
                seen.add(name)
                self.assertEqual((ROOT/name).read_bytes(), src)
        sparse = {s["source"] for s in CAT["machines"] if s["syntax"] == "sparse-marked"}
        self.assertEqual(seen, {str(f.relative_to(ROOT)) for f in ROOT.rglob("*.tm")} | sparse)
        self.assertEqual((len(seen), len(hashes)), (38,28))
        self.assertEqual({s["id"] for s in CAT["machines"]}, set(EVENTS))

    def test_observer_examples(self):
        m26 = ROOT/"pa-independent-beepers/machines/M26"
        self.assertEqual((m26/"events.tsv").read_text().splitlines(),
                         ["state\tread\tlabel", "11\t0\tbeep"])
        m27 = ROOT/"pa-independent-beepers/machines/M27"
        self.assertEqual((m27/"events.tsv").read_text().splitlines(),
                         ["state\tread\tlabel", "16\t0\tbeep"])
        for name, modes, warmup in (
            ("pa26", "sidecar", [12,16,56,60]),
            ("pa27", "sidecar", [14,107]),
            ("pa28", "entry", [14,15,16]),
            ("pa26-state27", "entry", [12,16,56,60]),
        ):
            spec = next(s for s in CAT["machines"] if s["id"] == name)
            table = literal(ROOT/spec["source"])
            trace, tape, head, state = [], set(), 0, EVENTS[name][0]
            for step in range(1, 501):
                read = str(int(head in tape))
                write, move, nxt = table[state,read]
                beep = f"{state}/{read}" in EVENTS[name][1] if modes == "sidecar" else nxt == DESIGNATED_STATE[name]
                if beep:
                    trace.append(step)
                if state == "16" and read == "1" and modes == "sidecar":
                    self.assertFalse(beep)
                (tape.add if write == "1" else tape.discard)(head)
                head += 1 if move == "R" else -1
                state = nxt
            self.assertEqual(trace[:len(warmup)],warmup)

    def test_stair_companion_projection(self):
        p = ROOT / "pa-independent-beepers/machines"
        stair = literal(p / "M26/machine.tm")
        companion = literal(p / "M27StairState/machine.tm")
        rename = {"0": "19", "19": "0", "26": "2"}
        project = lambda q: rename.get(q, q)
        self.assertEqual(project(EVENTS["pa26-state27"][0]), EVENTS["pa26"][0])
        for (q, bit), (w, d, nxt) in companion.items():
            self.assertEqual((w, d, project(nxt)), stair[project(q), bit])
            self.assertEqual(nxt == "26", (project(q), bit) == ("11", "0"))

    def test_display_and_metadata(self):
        for spec in CAT["machines"]:
            if spec["syntax"] == "sparse-marked":
                continue
            key = spec["id"]
            initial, event = EVENTS[key]
            exp = literal(ROOT/spec["source"])
            self.assertEqual(len(exp),2*spec["states"])
            for is_preview, path in [(False, key+".svg"), (True, key+"-preview.svg")]:
                if is_preview and spec["role"] == "pipeline":
                    continue
                with self.subTest(machine=key, preview=is_preview):
                    pic = ET.parse(ROOT/"atlas"/path).getroot()
                    self.assertIsNotNone(pic.find(SVG+"title"))
                    self.assertIsNotNone(pic.find(SVG+"desc"))
                    self.assertTrue(pic.get("viewBox").startswith("0 0 "))
                    self.assertFalse(any(t.tag == SVG+"script" for t in pic.iter()))
                    hydra = key in {"buchholz59", "buchholz60"}
                    initial_label = initial[1:] if hydra else initial
                    self.assertTrue(any(t.text.startswith("START " + initial_label + " ·")
                                        for t in pic.findall(SVG+"text") if t.text))
                    designated = DESIGNATED_STATE.get(key)
                    badges = [node for node in pic.findall(SVG+"g")
                              if "data-designated-state" in node.attrib]
                    self.assertEqual([n.get("data-designated-state") for n in badges],
                                     [] if designated is None else [designated])
                    labels = [t.text for t in pic.findall(SVG+"text")]
                    if hydra:
                        self.assertFalse(any(re.search(r"\bq[0-9]+", t.text or "")
                                             for t in pic.iter() if t.tag in {SVG+"text", SVG+"title", SVG+"desc"}))
                        row_labels = [t.text for t in pic.findall(SVG+"text")
                                      if t.get("font-size") == "14" and t.get("text-anchor") == "middle"]
                        self.assertEqual(row_labels, ["0", "3"] if is_preview
                                         else [str(i) for i in range(spec["states"])])
                    self.assertGreaterEqual(labels.count("WRITE"), 2)
                    self.assertEqual(labels.count("WRITE"), labels.count("MOVE"))
                    self.assertEqual(labels.count("WRITE"), labels.count("NEXT"))
                    tape_key = [t for t in pic.findall(SVG+"rect") if t.get("data-symbol-use") == "key"]
                    self.assertEqual([t.get("data-tape-symbol") for t in tape_key], ["0", "1"])
                    self.assertEqual([t.get("fill") for t in tape_key], ["#ffffff", "#000000"])
                    headers = [t for t in pic.findall(SVG+"rect") if t.get("data-symbol-use") == "read"]
                    self.assertEqual(len(headers), labels.count("WRITE"))
                    self.assertEqual([t.get("data-tape-symbol") for t in headers],
                                     ["0", "1"]*(len(headers)//2))
                    self.assertEqual([t.get("fill") for t in headers],
                                     ["#ffffff", "#000000"]*(len(headers)//2))
                    self.assertEqual(labels.count("READ"), len(headers))
                    legends = [n for n in pic.findall(SVG+"g") if "data-legend" in n.attrib]
                    self.assertEqual({n.get("data-legend") for n in legends},
                                     {"BEEP"} if designated is not None else set(event.values()))
                    cells = {}
                    for node in pic.findall(SVG+"g"):
                        if node in legends:
                            continue
                        if node in badges:
                            self.assertEqual([t.text for t in node.findall(SVG+"text")], [designated])
                            continue
                        a = node.attrib
                        q, r = a["data-state"],a["data-read"]
                        self.assertNotIn((q,r), cells)
                        cells[q,r] = a["data-write"],a["data-move"],a["data-to"]
                        label = event.get(q+r if q.isalpha() else q+"/"+r, "-")
                        self.assertEqual(a["data-event"], label)
                        shown = [t.text for t in node.findall(SVG+"text")]
                        move, dest = exp[q,r][1:]
                        self.assertEqual(shown, [move, dest[1:] if hydra else dest])
                        writes = [t for t in node.findall(SVG+"rect") if t.get("data-symbol-use") == "write"]
                        self.assertEqual([t.get("data-tape-symbol") for t in writes], [exp[q,r][0]])
                        self.assertEqual(writes[0].get("fill"),
                                         "#ffffff" if exp[q,r][0] == "0" else "#000000")
                        self.assertEqual(writes[0].get("aria-label"), "Write symbol "+exp[q,r][0])
                        markers = [t for t in node.findall(SVG+"path") if t.get("data-marker")]
                        self.assertEqual([t.get("data-marker") for t in markers],
                                         [] if label == "-" else [label])
                        if markers:
                            legend = next(n for n in legends if n.get("data-legend") == label)
                            symbol = next(t for t in legend.findall(SVG+"path"))
                            for attr in ("d", "fill", "stroke"):
                                self.assertEqual(symbol.get(attr), markers[0].get(attr))
                    subset = {initial} | {p.split("/")[0] if "/" in p else p[0] for p in event}
                    if designated is not None:
                        subset.add(designated)
                    self.assertEqual(cells, {t:v for t,v in exp.items()
                                            if not is_preview or t[0] in subset})

    def test_sparse_cells_and_holes(self):
        for spec in CAT["machines"]:
            if spec["syntax"] != "sparse-marked":
                continue
            src = (ROOT/spec["source"]).read_text(encoding="utf-8").splitlines()
            expected = {}
            for line in src:
                q, r, w, d, n, event = line.split()
                self.assertNotIn((q, r), expected)
                expected[q, r] = w, {"-1":"L", "1":"R"}[d], n, {"-":"-", "PRE":"BEEP"}[event]
            self.assertEqual(len(expected), spec["arms"])
            states = {q for q, _ in expected} | {v[2] for v in expected.values()}
            start = str(spec["start"])
            event_states = [q for (q, _), v in expected.items() if v[-1] != "-"]
            order = list(dict.fromkeys([start, *event_states, *sorted(states, key=int)]))
            display = {q: str(i) for i, q in enumerate(order)}
            inks = sorted({r for _, r in expected} | {v[0] for v in expected.values()}, key=int)
            for is_preview, suffix in [(False, ""), (True, "-preview")]:
                with self.subTest(machine=spec["id"], preview=is_preview):
                    pic = ET.parse(ROOT/"atlas"/(spec["id"]+suffix+".svg")).getroot()
                    shown = order[:1+len(set(event_states) - {start})] if is_preview else order
                    selected = set(shown)
                    row_labels = [t.text for t in pic.findall(SVG+"text")
                                  if t.get("font-size") == "14" and t.get("text-anchor") == "middle"]
                    self.assertEqual(row_labels, [str(i) for i in range(len(shown))])
                    column_labels = [t.text for t in pic.findall(SVG+"text")
                                     if t.get("font-size") == "11" and t.get("class") == "heading"
                                     and t.get("text-anchor") == "middle"]
                    self.assertEqual(column_labels, [str(i) for i in range(len(inks))])
                    got, vacant = {}, set()
                    for node in pic.findall(SVG+"g"):
                        if "data-state" in node.attrib:
                            q, r = (node.get("data-state"), node.get("data-read"))
                            self.assertNotIn((q, r), got)
                            got[q, r] = tuple(node.get("data-"+k) for k in ("write", "move", "to", "event"))
                            w, move, dest, _ = got[q, r]
                            self.assertEqual([t.text for t in node.findall(SVG+"text")],
                                             [str(inks.index(w)), move, display[dest]])
                        elif "data-undefined-state" in node.attrib:
                            vacant.add((node.get("data-undefined-state"), node.get("data-undefined-read")))
                    self.assertEqual(got, {k:v for k,v in expected.items() if k[0] in selected})
                    self.assertEqual(vacant, {(q,r) for q in selected for r in inks} - set(got))
                    self.assertEqual([(q,r) for (q,r), v in got.items() if v[-1] != "-"], [("25","6")])
                    texts = {n.text for n in pic.iter(SVG+"text")}
                    self.assertIn("PRE0", texts)
                    self.assertIn("START 0 · HEAD 0 · All-zero start tape", texts)
                    self.assertIn("MARKED TRANSITIONS  /  PRE0 at state 1", texts)
                    self.assertTrue({f"{i}→{q}" for i, q in enumerate(order)} <=
                                    {token for t in texts if t for token in t.split()})
                    self.assertTrue({f"{i}→{ink}" for i, ink in enumerate(inks)} <= texts)
                    keys = [n for n in pic.findall(SVG+"rect") if n.get("data-symbol-use") == "key"]
                    self.assertEqual([n.get("data-tape-symbol") for n in keys], inks)
                    self.assertEqual(len({n.get("fill") for n in keys}), len(inks))

    def test_clickable_machine_figures(self):
        cases = {
            "collatz/evaluator12": [("collatz12", True)],
            "collatz/cycle16": [("collatz16", True)],
            "collatz/beeping17": [("collatz17", True)],
            "pa-independent-beepers": [("pa26", False), ("pa26-state27", False)],
            "pa-independent-beepers/machines/M26": [("pa26", True)],
            "pa-independent-beepers/machines/M27StairState": [("pa26-state27", True)],
            "pa-independent-beepers/machines/M27": [("pa27", True)],
            "pa-independent-beepers/machines/M28": [("pa28", True)],
            "pa-soundness-236": [("pa236", False)],
            "z2-graph-clock": [("z2-clock93-13", False), ("z2-clock94-12", False)],
            "p-equals-np-285": [("pnp285", False)],
            "np-equals-conp/beeper266": [("npconp266", False)],
            "np-equals-conp/beeper284": [("npconp284", False)],
        }
        for page, figures in cases.items():
            path = ROOT / page
            text = (path/"README.md").read_text(encoding="utf-8")
            links = re.findall(r"\[!\[[^\]]+\]\(([^ )]+)\)\]\(([^ )]+)\)", text)
            linked = {((path/src).resolve(), (path/href).resolve()) for src, href in links}
            for key, full_inline in figures:
                with self.subTest(page=page, machine=key):
                    svg = ROOT/"atlas"/(key+".svg")
                    inline = svg if full_inline else ROOT/"atlas"/(key+"-preview.svg")
                    self.assertIn((inline, svg), linked)
                    self.assertTrue(inline.is_file())
                    self.assertTrue(svg.is_file())

    def test_companion_figures_are_links_only(self):
        cases = {
            "pa-soundness-236": {"pa237", "pa804", "pa926"},
            "p-equals-np-285": {"pnp286"},
            "np-equals-conp/beeper266": {"npconp267"},
            "np-equals-conp/beeper284": {"npconp285"},
        }
        for page, archives in cases.items():
            text = (ROOT / page / "README.md").read_text(encoding="utf-8")
            embeds = re.findall(r"!\[[^\]]*\]\(([^ )]+)\)", text)
            for key in archives:
                with self.subTest(page=page, atlas=key):
                    self.assertRegex(text, rf"(?<!!)\[[^\]]+\]\([^)]*/{key}\.svg\)")
                    self.assertFalse(any(Path(src).stem in {key, key + "-preview"}
                                         for src in embeds))

    def test_atlas_links(self):
        # Only new atlas-navigation links; do not claim a legacy proof-link audit.
        pages = [ROOT/"atlas/README.md",ROOT/"README.md"]
        pages += [p for p in ROOT.glob("*/README.md") if p.parent.name != "atlas"]
        pages += [p for p in ROOT.glob("*/*/README.md") if
                  p.parent.parent.name in {"collatz","np-equals-conp"}]
        pages += list(ROOT.glob("pa-independent-beepers/machines/*/README.md"))
        count = 0
        for p in pages:
            for target in re.findall(r"\]\(([^ )]+)\)",p.read_text(encoding="utf-8")):
                if "atlas/" in target or p.parent == ROOT/"atlas":
                    self.assertTrue((p.parent/target).is_file(),(p,target))
                    count += 1
        self.assertGreaterEqual(count,45)


if __name__ == "__main__":
    unittest.main(verbosity=2)
