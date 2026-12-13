#!/usr/bin/env python3
"""Use the public standard atlas script without changing its display conventions."""
from hashlib import sha256
from pathlib import Path
from runpy import run_path
import sys

here = Path(__file__).resolve().parent
atlas = run_path(sys.argv[1])
raw = (here / "trial114.raw").read_bytes()
digest = "0897c6cf3923ac43ed319f4c944fe934905ffc51cc3386ddce458b1d9ed6247d"
assert sha256(raw).hexdigest() == digest
spec = dict(
    id="z2-clock114-23-7", title="Seven-symbol Z₂ beeper",
    summary="114 defined arms · exact blank-start PRE0 recurrence",
    role="machine", syntax="sparse-marked", observer="pre0",
    start=42, blank=0, head=0, states=23, symbols=7, arms=114,
    sha256=digest,
)
machine = atlas["parse_source"](raw.decode("utf-8"), spec)
assert set(machine[3]) == {("36", "1")}
(here / "z2-clock114-23-7.svg").write_text(atlas["render"](spec, machine), encoding="utf-8")
