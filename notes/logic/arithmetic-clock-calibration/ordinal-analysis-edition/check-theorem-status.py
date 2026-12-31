"""Check or regenerate the printed status table from the exact claim index.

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
parser.add_argument("--write", action="store_true", help="regenerate table and exact theorem locators")
args = parser.parse_args()
index_path = root / "claim-index.json"
old = json.loads(index_path.read_text())
meta = {c["id"]: c for c in old["claims"]}
assert len(meta) == len(old["claims"])
names = {"theorem": "Thm.", "proposition": "Prop.", "corollary": "Cor."}

def tex_scope(scope):
    # Existing mathematical TeX scopes remain valid; inline Markdown code
    # in the living index is rendered as a breakable monospaced locator.
    scope = re.sub(r"`([^`]+)`", lambda m: r"\nolinkurl{" + m[1] + "}", scope)
    replacements = {
        "Π¹₁-CA₀": r"$\Pi^1_1$-CA$_0$",
        "ω³": r"$\omega^3$",
        "ω": r"$\omega$",
        "γ": r"$\gamma$",
    }
    for a,b in replacements.items():
        scope = scope.replace(a,b)
    # New evidence often names Lean declarations without Markdown backticks.
    # Protect existing math and explicit TeX locators, and typeset bare
    # qualified identifiers as breakable literal names.
    protected = re.split(r"(\\[A-Za-z]+\{[^{}]*\}|\$[^$]*\$)", scope)
    pattern = re.compile(r"(?<![A-Za-z0-9_])(?:[A-Za-z][A-Za-z0-9_]*\.)+[A-Za-z][A-Za-z0-9_]*(?:/[A-Za-z][A-Za-z0-9_]*)?")
    for i in range(0, len(protected), 2):
        plain = protected[i]
        parts = pattern.split(plain)
        matches = list(pattern.finditer(plain))
        result=[]
        for j,part in enumerate(parts):
            result.append(part.replace("_",r"\_"))
            if j<len(matches):
                result.append(r"\nolinkurl{"+matches[j][0]+"}")
        protected[i]="".join(result)
    return "".join(protected).replace(r"\nolinkurl{", r"\leanloc{")

out = [
    r"\footnotesize",
    r"\begin{longtable}{@{}p{.19\linewidth}p{.15\linewidth}>{\raggedright\arraybackslash}p{.58\linewidth}@{}}",
    r"\caption{Status of the numbered main theorems, propositions and corollaries. Internal locators refer to the final article numbering.}\label{tab:status}\\",
    r"\toprule Article and result & Status & Scope or named witness\\ \midrule\endfirsthead",
    r"\toprule Article and result & Status & Scope or named witness\\ \midrule\endhead",
]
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
    link = (r" \href{" + witness + r"}{[source]}") if witness else ""
    prefix = "Introduction" if n==0 else f"Article {n}"
    out.append(f"{prefix}, {names[kind]}~{num} & {status} & {tex_scope(scope)}{link}" + r"\\[2pt]")
    result = {"id":ident,"article":n,"kind":kind,"label":lab,"number":num,
            "source":"frontmatter.tex" if n==0 else folder+"/manuscript.tex","line":source.count("\n",0,start)+1,
            "statement":text.strip(),"formalization_status":status,"scope":scope,
            "source_sha256":hashlib.sha256(source.encode()).hexdigest()}
    if witness: result["witness_url"] = witness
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
out += [r"\bottomrule\end{longtable}",r"\normalsize"]
if missing: raise SystemExit(f"Missing theorem labels / scope assignments: {missing}")
updated=re.sub(r"% STATUS-TABLE-BEGIN.*?% STATUS-TABLE-END",
               lambda _: "% STATUS-TABLE-BEGIN\n"+"\n".join(out)+"\n% STATUS-TABLE-END",s,flags=re.S)
assert updated.count("% STATUS-TABLE-BEGIN")==1 and updated.count("% STATUS-TABLE-END")==1
c["source_sha256"]=hashlib.sha256(updated.encode()).hexdigest()
c["line"]=updated.count("\n",0,m.start())+1
claims.append(c)
assert set(meta)=={c["id"] for c in claims}, "Missing or unexpected claim IDs"
index={"format":old["format"],"scope":old["scope"],"claims":claims}
j=json.dumps(index,ensure_ascii=False,indent=2)+"\n"
evidence_path = root / "EVIDENCE.md"
evidence_title = "| Statement | Status | Evidence scope |"
evidence_prefix = evidence_path.read_text().split(evidence_title,1)[0]
markdown_rows = [evidence_title,"|---|---|---|"]
for claim in claims:
    prefix = "Introduction" if claim["article"]==0 else f"Article {claim['article']}"
    name = f"{prefix}, {claim['kind'].capitalize()} {claim['number']}"
    link = f"{claim['source']}#L{claim['line']}"
    scope = claim["scope"].replace("|", r"\|").replace("\n", " ")
    if claim.get("witness_url"): scope += f" [Source]({claim['witness_url']})"
    markdown_rows.append(f"| [{name}]({link}) | {claim['formalization_status']} | {scope} |")
evidence = evidence_prefix + "\n".join(markdown_rows) + "\n\n"
if args.write:
    evidence_path.write_text(evidence)
    p.write_text(updated)
    index_path.write_text(j)
else:
    assert updated==s, "Theorem status table is stale: run --write after building Articles 1--6."
    assert index_path.read_text()==j, "Claim index is stale."
    assert evidence_path.read_text()==evidence, "Evidence table is stale."
print(f"Verified {len(claims)} named main statements against source and TeX numbering.")
