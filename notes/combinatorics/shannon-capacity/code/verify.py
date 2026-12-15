"""Verify the marked length-300 construction and the asymptotic lower bound."""

import argparse
import json
from pathlib import Path

import inputs
from arithmetic import Counting
from anchors import check, lists
from batches import batch_weights
from layout import WIDTHS, reference_size
from physical import require, side_codes
from rectangles import coefficients

HERE = Path(__file__).resolve().parent
LOWER = "3.258849407268533348890148094957"


def reference(data):
    cert = data["certificate"]
    exact = Counting()
    seed, sides, _ = side_codes(data, {}, exact)
    require({k: (p + q, q) for k, (p, q) in sides.items()} ==
            {int(k): tuple(map(int, v)) for k, v in cert["sideCounts"].items()},
            "reference side counts")
    previous = reference_size(data, seed, sides, exact)
    require(previous == int(cert["M"]), "reference size")
    print("Reference size", previous)


def verify(data):
    reference(data)
    count = Counting(LOWER)
    edits = json.loads((HERE / "sides.json").read_bytes())
    seed, sides, base_data = side_codes(data, edits, count)
    layout = json.loads((HERE / "layout.json").read_bytes())
    length = 2 * sum(WIDTHS)
    require(length == 300, "word length")
    tables = batch_weights(base_data, count, lists(layout))
    subcodes = {k: tables[(k,) * 4] for k in range(1, 10)}
    anchors, blocks = coefficients(seed, sides, layout, count, subcodes)
    surplus = check(layout, tables, anchors, blocks, count)
    print("Base length", length)
    print("Unmarked left surplus in 10^-45 units, floored", surplus)
    print("Strict lower endpoint", LOWER)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory for the five pinned data files")
    parser.add_argument("--fetch", action="store_true", help="download any missing data files")
    args = parser.parse_args()
    verify(inputs.read(args.directory, args.fetch))
