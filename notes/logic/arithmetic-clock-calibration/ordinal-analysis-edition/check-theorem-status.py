"""Check or regenerate the separate theorem-to-source evidence index.

The claim-index.json is the canonical reviewed status/scope inventory.
Editorial movements of unchanged theorem statements update line numbers,
hashes and TeX numbering; changed statements require deliberate review of
their status before regenerating the edition.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--write", action="store_true", help="regenerate external evidence table and exact theorem locators")
args = parser.parse_args()
index_path = root / "claim-index.json"
old = json.loads(index_path.read_text())
meta = {c["id"]: c for c in old["claims"]}
assert len(meta) == len(old["claims"])
claims=[]
missing=[]
def read_claim(source, n, folder, kind, lab, num, start, text):
    ident=f"{n}:{lab}"
    prev=meta.get(ident)
    if not prev or not num:
        missing.append((ident, "missing metadata or TeX number"))
        return
    if prev["statement"] != text.strip():
        raise SystemExit(f"Statement changed: {ident}. Review its evidence and update the canonical statement deliberately.")
    status, scope = prev["formalization_status"], prev["scope"]
    witness = prev.get("witness_url")
    result = {"id":ident,"article":n,"kind":kind,"label":lab,"number":num,
            "source":"frontmatter.tex" if n==0 else folder+"/manuscript.tex","line":source.count("\n",0,start)+1,
            "statement":text.strip(),"formalization_status":status,"scope":scope,
            "source_sha256":hashlib.sha256(source.encode()).hexdigest()}
    if witness: result["witness_url"] = witness
    if prev.get("additional_witness_urls"):
        urls = prev["additional_witness_urls"]
        assert isinstance(urls, list) and len(urls) == len(set(urls))
        result["additional_witness_urls"] = urls
    return result

for n in range(0,7):
    folder = "" if n==0 else next(root.glob(f"0{n}-*")).name
    source_path = root/"frontmatter.tex" if n==0 else root/folder/"manuscript.tex"
    source = source_path.read_text()
    aux = source_path.with_suffix(".aux").read_text()
    nums = dict(re.findall(r"\\newlabel\{([^}]+)\}\{\{([^}]+)\}\{",aux))
    for m in re.finditer(r"\\begin\{(theorem|proposition|corollary)\}",source):
        end=source.index(r"\end{"+m[1]+"}",m.end())
        chunk=source[m.end():end]
        lab=re.search(r"\\label\{([^}]+)\}",chunk[:300])
        if not lab:
            missing.append((n,m[1],chunk[:160]))
            continue
        c=read_claim(source,n,folder,m[1],lab[1],nums.get(lab[1]),m.start(),chunk)
        if c: claims.append(c)

p=root/"07-formalization/manuscript.tex"
s=p.read_text()
m=re.search(r"\\begin\{proposition\}\[Formalizing a trace reduction\]",s)
if not m: raise SystemExit("Article 7 proposition not found")
end=s.index(r"\end{proposition}",m.end())
chunk=s[m.end():end]
c=read_claim(s,7,"07-formalization","proposition","prop:trace-reduction","1",m.start(),chunk)
if not c: raise SystemExit("Article 7 evidence missing")
if missing: raise SystemExit(f"Missing theorem labels / scope assignments: {missing}")
assert "% STATUS-TABLE-BEGIN" not in s, "The proof-status ledger belongs in the source crosswalk, not the manuscript."
c["source_sha256"]=hashlib.sha256(s.encode()).hexdigest()
c["line"]=s.count("\n",0,m.start())+1
claims.append(c)
assert set(meta)=={c["id"] for c in claims}, "Missing or unexpected claim IDs"
index={"format":old["format"],"scope":old["scope"],"claims":claims}
j=json.dumps(index,ensure_ascii=False,indent=2)+"\n"
evidence_path = root / "EVIDENCE.md"
evidence_title = "| Statement | Status | Evidence scope |"
evidence_prefix = evidence_path.read_text().split(evidence_title,1)[0]
evidence_prefix = re.sub(r"guide to the \d+ indexed mathematical statements", f"guide to the {len(claims)} indexed mathematical statements", evidence_prefix)
markdown_rows = [evidence_title,"|---|---|---|"]
for claim in claims:
    prefix = "Introduction" if claim["article"]==0 else f"Article {claim['article']}"
    name = f"{prefix}, {claim['kind'].capitalize()} {claim['number']}"
    link = f"{claim['source']}#L{claim['line']}"
    scope = claim["scope"].replace("|", r"\|").replace("\n", " ")
    if claim.get("witness_url"): scope += f" [Source]({claim['witness_url']})"
    for k, url in enumerate(claim.get("additional_witness_urls", []), 2):
        scope += f" [Source {k}]({url})"
    markdown_rows.append(f"| [{name}]({link}) | {claim['formalization_status']} | {scope} |")
evidence = evidence_prefix + "\n".join(markdown_rows) + "\n\n"
if args.write:
    evidence_path.write_text(evidence)
    index_path.write_text(j)
else:
    assert index_path.read_text()==j, "Claim index is stale."
    assert evidence_path.read_text()==evidence, "Evidence table is stale."
print(f"Verified {len(claims)} named main statements against source and TeX numbering.")
