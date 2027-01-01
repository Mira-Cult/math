#!/usr/bin/env python3
"""Inventory repository Lean source, separate from Lake's dependency replay.

Run from any directory: python lean/tools/audit_library_layout.py --root lean
Use --strict-duplicates in CI to reject duplicated nontrivial implementations
(after removing their import headers). Namespace-normalized matches are
advisory only: similar declarations in different namespaces need not denote
the same mathematical object.

This is a source-layout audit, not a Lean proof check or a complete parser.
It never rewrites any source and deliberately ignores .lake dependencies.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
import re
from pathlib import Path

DECL = re.compile(
    r"^\s*(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+)*"
    r"(?:def|theorem|lemma|instance|structure|inductive|abbrev|class)\b", re.M
)
IMPORT = re.compile(r"^(?:public |private )?import\s+(.+)$")
NAMESPACE = re.compile(r"^\s*(?:namespace\s+[\w.]+|end(?:\s+[\w.]+)?)\s*$", re.M)


def uncomment(source: str) -> str:
    """Drop nested block comments and line comments while preserving lines.

    Quoted strings retain their contents, so comment-like text in a string
    does not spuriously make distinct implementations equal.
    """
    out = []
    i = depth = 0
    quoted = False
    while i < len(source):
        if not quoted and source.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth:
            if source.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                if source[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if not quoted and source.startswith("--", i):
            end = source.find("\n", i)
            i = len(source) if end < 0 else end
            continue
        c = source[i]
        out.append(c)
        i += 1
        if quoted and c == "\\" and i < len(source):
            out.append(source[i])
            i += 1
        elif c == '"':
            quoted = not quoted
    return "".join(out)


def split_header(source: str) -> tuple[list[str], str]:
    imports = []
    lines = source.splitlines()
    for n, line in enumerate(lines):
        line = line.strip()
        if not line or line in {"module", "prelude"}:
            continue
        if match := IMPORT.fullmatch(line):
            imports.extend(match.group(1).split())
            continue
        return imports, "\n".join(lines[n:])
    return imports, ""


def package_of(path: Path, root: Path) -> Path:
    for p in path.parents:
        if p == root:
            return root
        if (p / "lakefile.toml").is_file() or (p / "lakefile.lean").is_file():
            return p
    return root


def production(path: Path) -> bool:
    return not any(part.casefold() in {"tests", "test", "examples", "example", "replay", "verification", "audit"}
                   for part in path.parts[:-1])


def digest(body: str) -> str:
    # Preserve all internal token/string spacing. Only discard blank lines
    # and trailing horizontal whitespace (no re-tokenization of strings).
    canon = "\n".join(line.rstrip() for line in body.splitlines() if line.strip())
    return hashlib.sha256(canon.encode()).hexdigest()


def audit(root: Path) -> dict:
    root = root.resolve()
    records = []
    exact = collections.defaultdict(list)
    approximate = collections.defaultdict(list)
    module_owners = collections.defaultdict(set)
    packages = collections.defaultdict(collections.Counter)
    for path in sorted(root.rglob("*.lean")):
        rel = path.relative_to(root)
        if any(part.startswith(".") or part in {"build", "__pycache__"} for part in rel.parts):
            continue
        if path.name == "lakefile.lean":
            continue
        package = package_of(path, root)
        owner = str(package.relative_to(root))
        module = ".".join(path.relative_to(package).with_suffix("").parts)
        source = path.read_text(encoding="utf-8")
        imports, body = split_header(uncomment(source))
        ndecl = len(DECL.findall(body))
        metrics = packages[owner]
        metrics["modules"] += 1
        metrics["source_lines"] += len(source.splitlines())
        metrics["source_bytes"] += len(source.encode())
        metrics["declaration_heads"] += ndecl
        metrics["test_example_modules"] += int(not production(rel))
        metrics["import_only_modules"] += int(not body.strip())
        metrics["short_modules_le_50_lines"] += int(len(source.splitlines()) <= 50)
        metrics["adapter_interface_mentions"] += int(bool(re.search(
            r"\b(?:Capability\.|Provides\b|AdapterProfile\b|Scoped\.)", body)))
        module_owners[module].add(owner)
        records.append((owner, module, imports, production(rel)))
        # Never classify trivial imports or an empty file as a duplicate.
        # The strict test is intentionally conservative.
        if ndecl and len(body.strip()) >= 150:
            exact[digest(body)].append(str(rel))
            approximate[digest(NAMESPACE.sub("", body))].append(str(rel))
    duplicate = sorted(sorted(v) for v in exact.values() if len(v) > 1)
    exact_sets = {tuple(v) for v in duplicate}
    candidates = sorted(sorted(v) for v in approximate.values()
                        if len(v) > 1 and tuple(sorted(v)) not in exact_sets)
    edges = collections.defaultdict(set)
    test_edges = collections.defaultdict(set)
    unresolved = collections.defaultdict(set)
    for owner, _, imports, is_production in records:
        for m in imports:
            owners = module_owners.get(m, set()) - {owner}
            if len(owners) == 1:
                (edges if is_production else test_edges)[owner].update(owners)
            elif m not in module_owners and not m.split(".")[0] in {
                "Init", "Lean", "Std", "Mathlib", "Aesop", "Batteries", "Qq",
                "ProofWidgets", "Plausible", "ImportGraph", "LeanSearchClient"
            }:
                unresolved[owner].add(m)
    import graphlib
    try:
        list(graphlib.TopologicalSorter(edges).static_order())
        cycle = []
    except graphlib.CycleError as error:
        cycle = error.args[1]
    return {
        "production_package_cycle_candidate": cycle,
        "test_example_import_edges": {k: sorted(v) for k, v in sorted(test_edges.items())},
        "source_modules": len(records),
        "source_lines": sum(m["source_lines"] for m in packages.values()),
        "source_bytes": sum(m["source_bytes"] for m in packages.values()),
        "packages": {k: dict(v) for k, v in sorted(packages.items())},
        "package_import_edges": {k: sorted(v) for k, v in sorted(edges.items())},
        "ambiguous_module_names": {m: sorted(v) for m, v in sorted(module_owners.items())
                                   if len(v) > 1},
        "unresolved_local_import_candidates": {k: sorted(v) for k, v in sorted(unresolved.items())},
        "duplicate_implementations": duplicate,
        "namespace_normalized_candidates": candidates,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    ap.add_argument("--json", type=Path)
    ap.add_argument("--strict-duplicates", action="store_true")
    args = ap.parse_args()
    result = audit(args.root)
    if args.json:
        args.json.write_text(json.dumps(result, indent=2) + "\n")
    print(f"{result['source_modules']} source modules; "
          f"{result['source_lines']:,} lines; "
          f"{len(result['packages'])} package roots.")
    for package, metrics in sorted(result["packages"].items(),
                                   key=lambda kv: -kv[1]["modules"]):
        print(f"{package:56} {metrics['modules']:4} modules "
              f"{metrics['source_lines']:8,} lines "
              f"{metrics['import_only_modules']:3} import-only")
    for label in ("duplicate_implementations", "namespace_normalized_candidates"):
        print(f"\n{label}: {len(result[label])}")
        for group in result[label]:
            print("  " + " | ".join(group))
    print("Production import cycle candidate:", result["production_package_cycle_candidate"] or "none")
    print(f"Ambiguous module names: {len(result['ambiguous_module_names'])}; "
          "inspect --json for package owners and unresolved local imports.")
    return int(args.strict_duplicates and bool(result["duplicate_implementations"]))


if __name__ == "__main__":
    raise SystemExit(main())
