#!/usr/bin/env python3
"""Build all standalone articles, then assemble and verify the linked volume.

Requires a standard pdfLaTeX installation (amsmath, amsthm, mathtools,
geometry, hyperref, pdfpages, booktabs, array, tabularx, microtype)
and Python 3 with PyMuPDF. Run from any directory. --links-only
restores and verifies annotations after an already completed LaTeX build.
"""
from __future__ import annotations
import argparse
from collections import Counter
import hashlib
import json
import re
import subprocess
from pathlib import Path
import fitz

ROOT = Path(__file__).resolve().parent

def compile_tex(path: Path) -> None:
    # An initial build and two settling passes for references and contents.
    for pass_no in range(3):
        with path.with_suffix(f".build{pass_no+1}.log").open("wb") as log:
            subprocess.run(["pdflatex", "-no-shell-escape", "-halt-on-error",
                            "-interaction=nonstopmode", path.name],
                           cwd=path.parent, stdout=log, stderr=subprocess.STDOUT,
                           check=True)

def text(page: fitz.Page) -> str:
    return " ".join(page.get_text().split())

def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()

def norm(s: str) -> str:
    return " ".join(s.split())

def link_copy(src: fitz.Document, target: fitz.Document, first: int) -> int:
    count = 0
    for i, page in enumerate(src):
        out = target[first + i]
        x = out.rect.width / page.rect.width
        y = out.rect.height / page.rect.height
        for old in out.get_links():
            out.delete_link(old)
        for ln in page.get_links():
            r = ln["from"]
            new = {"from": fitz.Rect(r.x0*x, r.y0*y, r.x1*x, r.y1*y)}
            if ln["kind"] == fitz.LINK_URI:
                new.update(kind=fitz.LINK_URI, uri=ln["uri"])
            elif ln["kind"] in (fitz.LINK_GOTO, fitz.LINK_NAMED):
                j = ln["page"]
                assert 0 <= j < len(src), ln
                to = ln.get("to", fitz.Point(0, 0))
                dest = src[j]
                rx = target[first+j].rect.width / dest.rect.width
                ry = target[first+j].rect.height / dest.rect.height
                # Named PDF destinations use the PDF bottom-origin coordinate.
                py = dest.rect.height-to.y if ln["kind"] == fitz.LINK_NAMED else to.y
                new.update(kind=fitz.LINK_GOTO, page=first+j,
                           to=fitz.Point(to.x*rx, py*ry), zoom=ln.get("zoom", 0))
            else:
                raise ValueError(f"Unexpected link type: {ln}")
            out.insert_link(new)
            count += 1
    return count

def explicit_contents_links(doc: fitz.Document) -> tuple[int, Counter]:
    """Resolve hyperref's named TOC links to explicit PDF GoTo actions.

    Some embedded readers do not resolve named destinations. Both titles and
    page numbers are linked; verify each printed entry before publishing.
    """
    rows = re.findall(r"\\contentsline\s*\{(?:part|section|subsection)\}[^\n]*\}\{(\d+)\}\{([^{}]+)\}%?$",
                      (ROOT/"volume.toc").read_text(), re.MULTILINE)
    assert len(rows) >= len(re.findall(r"\\Paper\{[^}]+\}\{[^}]+\}", (ROOT/"volume.tex").read_text()))
    expected = Counter(int(page)-1 for page, _ in rows)
    # Contents immediately follows the title and precedes the first entry.
    toc_pages = range(1, min(expected))
    observed = Counter()
    named = Counter()
    for i in toc_pages:
        page = doc[i]
        for link in page.get_links():
            assert link["kind"] in (fitz.LINK_GOTO, fitz.LINK_NAMED), link
            target = link["page"]
            assert 0 <= target < len(doc), link
            observed[target] += 1
            if link["kind"] == fitz.LINK_NAMED:
                name = link.get("nameddest")
                named[name] += 1
                dest = link.get("to", fitz.Point(0, 0))
                page.delete_link(link)
                page.insert_link({"kind": fitz.LINK_GOTO, "page": target,
                                  "from": link["from"],
                                  "to": fitz.Point(dest.x, doc[target].rect.height-dest.y),
                                  "zoom": link.get("zoom", 0)})
    assert set(observed) == set(expected), (observed, expected)
    assert all(observed[k] >= 2*v for k,v in expected.items()), (observed, expected)
    if named:
        assert all(named[name] >= 2 for _,name in rows), named
    return len(rows), observed

def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--links-only", action="store_true")
    args = parser.parse_args()
    entries = re.findall(r"\\Paper\{([^}]+)\}\{([^}]+)\}",
                         (ROOT/"volume.tex").read_text())
    assert entries and len(set(slug for slug, _ in entries))==len(entries)
    if not args.links_only:
        for slug, _ in entries:
            compile_tex(ROOT/"articles"/f"{slug}.tex")
        compile_tex(ROOT/"volume.tex")
    path = ROOT/"volume.pdf"
    doc = fitz.open(path)
    toc = doc.get_toc()
    # On a clean LaTeX build the source wrapper puts each article in the
    # volume at its section bookmark. If called again, ignore nested
    # bookmarks added by this script.
    outer = [row for row in toc if row[0] <= 2]
    titles = {norm(title): slug for slug, title in entries}
    starts = {}
    enriched = []
    manifests = []
    for row in outer:
        depth, title, page = row[:3]
        if norm(title) not in titles:
            enriched.append(row)
            continue
        slug = titles[norm(title)]
        assert slug not in starts
        first = page - 1
        starts[slug] = first
        article_path = ROOT/"articles"/f"{slug}.pdf"
        q = fitz.open(article_path)
        assert first + len(q) <= len(doc)
        for i, pg in enumerate(q):
            assert text(pg)==text(doc[first+i]), (slug, i+1, "page text different")
        n = link_copy(q, doc, first)
        enriched.append(row)
        for level, caption, pageno in q.get_toc():
            enriched.append([depth+level, caption, first+pageno])
        manifests.append(dict(slug=slug, first_page=page, pages=len(q),
                              links=n, tex_sha256=sha(article_path.with_suffix(".tex")),
                              pdf_sha256=sha(article_path)))
    assert len(starts)==len(entries), starts
    toc_entries, toc_targets = explicit_contents_links(doc)
    doc.set_toc(enriched)
    temp = ROOT/"volume.linked.pdf"
    doc.save(temp, garbage=3, deflate=True)
    doc.close()
    final = fitz.open(temp)
    assert all(1 <= row[2] <= len(final) for row in final.get_toc()), "broken bookmark"
    verified_toc = Counter()
    for i in range(1, min(toc_targets)):
        for link in final[i].get_links():
            assert link["kind"] == fitz.LINK_GOTO, link
            verified_toc[link["page"]] += 1
    assert verified_toc == toc_targets, (verified_toc, toc_targets)
    for m in manifests:
        first=m["first_page"]-1
        q=fitz.open(ROOT/"articles"/f'{m["slug"]}.pdf')
        for i, pg in enumerate(q):
            new=final[first+i]
            assert text(pg)==text(new)
            a,b=pg.get_links(),new.get_links()
            assert len(a)==len(b), (m["slug"],i,len(a),len(b))
            for x,y in zip(a,b):
                if x["kind"]==fitz.LINK_URI:
                    assert x["uri"]==y["uri"]
                else:
                    assert x["page"]+first==y["page"]
    receipt = dict(papers=len(manifests), manuscript_pages=sum(m["pages"] for m in manifests),
                   total_pages=len(final), bookmarks=len(final.get_toc()),
                   toc_entries=toc_entries, toc_links=sum(toc_targets.values()),
                   links=sum(len(pg.get_links()) for pg in final),
                   volume_sha256=sha(temp), articles=manifests)
    final.close()
    temp.replace(path)
    (ROOT/"build-receipt.json").write_text(json.dumps(receipt, indent=2)+"\n")
    print(json.dumps({k:v for k,v in receipt.items() if k != "articles"},indent=2))

if __name__=="__main__":
    main()
