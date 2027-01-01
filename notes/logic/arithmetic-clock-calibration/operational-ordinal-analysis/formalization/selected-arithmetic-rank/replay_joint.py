#!/usr/bin/env python3
"""Cold strict replay of the selected PA and ACA compiler cofinality theorems.

The checked source-side proof uses the modern shared arithmetic libraries.
This replay gives their shared overlapping imports the precise archived source
ABI: the definitions, proof constructors and compiler itself are not
modified. The only older rank adaptation is the already documented removal
of the unrelated modern positionRank lemma (no such API in the archive).
No repository writes, downloads, or generated axioms.
"""
from argparse import ArgumentParser
from pathlib import Path
from subprocess import run, PIPE, STDOUT
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from hashlib import sha256
import os, re, tarfile, json

ARCHIVE = "73d22b1baf7654437c5b51d93331587966e22f94d35a08071a21dba2e7c64274"
ALIASES = {
    "ArithmeticCalculus.Sorts": "Z3Source",
    "ArithmeticCalculus.Syntax": "Z3Source",
    "ArithmeticCalculus.Derivation": "Z3Source",
    "ArithmeticCalculus.Scope": "ApertureOpenWf",
    "ArithmeticCoding.Primitive": "AperturePrimitive",
    "ArithmeticCoding.Pairing": "AperturePointers",
    "ArithmeticCoding.PrimitiveOps": "AperturePR",
    "ArithmeticCoding.Word": "ApertureKB",
    "GradedClocks.Internal.ApertureFormula": "ApertureFormula",
    "GradedClocks.Internal.ApertureOrder": "ApertureDescent",
}
RANK = {
    "TreeOrdinalInterpretation.lean": "e7d87b7e607950ee9f804f411be42bd26b3210bb6e048c054982868c8fcf1afa",
    "InfinitaryTyped/Syntax.lean": "9494b9448fed19101676f3cce2ca90dc82fe5a77ee0237ec063a7e042ee934dc",
    "InfinitaryTyped/Rank.lean": "75182c0934c319aae98d897caf01e36aaccbcf122ce98310f86acdd733c8c663",
    "InfinitaryTyped/Normalize.lean": "ce8a6fd0aa58fe97cd66457228f236221eb5b80f8d6610de4c0cdba2da88dc7d",
    "InfinitaryTyped/Bound.lean": "b0313c40baa91398ed3dc62498ead293bf5047950a109e127a1342c4f8eb70a4",
}
PA = {
    "PAStockImport.lean": "bd1edee8a20ec219af2190876a7afcb59d03525099820c7098d8cc49ead544ae",
    "PAStockReader.lean": "7b034c7afb82f80b1cce3c455cafe466e5cbc9131cef1b9bf35d292e0efd60c7",
    "PAStockSource.lean": "ca90b0085ef4f0ad27fd171bd4677cb6452cc31f42ded2796f8f58f571255f60",
    "PAStockTransport.lean": "33b3038ea5c47fd64ee49437c20066bfd92772e0b655f336c87002841f6ff05a",
}

def checked(path, expected):
    data = path.read_bytes()
    if sha256(data).hexdigest() != expected:
        raise RuntimeError("unexpected bytes: " + str(path))
    return data

def modname(path):
    return path.removesuffix(".lean").replace("/", ".")

def verify_source_abi(src, public):
    """Check the precise shared declarations before replacing any imports."""
    def toks(s):
        s=re.sub(r"/-.*?-/", "", s, flags=re.S)
        s=re.sub(r"--[^\n]*", "", s)
        s=re.sub(r"^(import |namespace |end |open )[^\n]+", "", s, flags=re.M)
        return re.findall(r"[^\s]+", s)
    def old(name):return src[name].decode()
    def new(name):return (public/name).read_text()
    def same(a,b,label):
        if toks(a)!=toks(b):raise RuntimeError("shared source declaration changed: "+label)
    z="\n".join(new("arithmetic-calculus/ArithmeticCalculus/"+m+".lean") for m in ("Sorts","Syntax","Derivation"))
    before,after=toks(old("Z3Source")),toks(z)
    if before[:len(after)]!=after:raise RuntimeError("original Stock parser/checker prefix changed")
    for a,b in (
        ("ApertureOpenWf","arithmetic-calculus/ArithmeticCalculus/Scope.lean"),
        ("AperturePrimitive","arithmetic-coding/ArithmeticCoding/Primitive.lean"),
        ("AperturePR","arithmetic-coding/ArithmeticCoding/PrimitiveOps.lean"),
        ("ApertureFormula","graded-clocks/GradedClocks/Internal/ApertureFormula.lean"),
    ):same(old(a),new(b),a)
    op=old("AperturePointers")
    np=new("arithmetic-coding/ArithmeticCoding/Pairing.lean")
    same(op[op.index("def tri"):op.index("def diagonal")],np[np.index("def tri"):np.rindex("end ")],"pairing")
    ow,ok=old("ApertureWord"),old("ApertureKB")
    nw=new("arithmetic-coding/ArithmeticCoding/Word.lean")
    a,b=nw.index("theorem small"),nw.index("namespace Aperture.Code")
    same(ow,nw[:a]+nw[b:],"word pack and code")
    same(ok[ok.index("theorem small"):ok.index("def earlier")],nw[a:b],"word unpack")
    ob,nb=old("ApertureBridge"),new("graded-clocks/GradedClocks/Internal/ApertureBridge.lean")
    same(ob[ob.index("def graph "):ob.index("structure Input")],nb[nb.index("def graph "):nb.index("structure Input")],"original WO formula")
    print("Exact shared source ABI declaration checks passed",flush=True)

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("--archive",type=Path,required=True)
    p.add_argument("--public-lean",type=Path,required=True,help="lean/ directory of the public math repo")
    p.add_argument("--pa-source",type=Path,required=True)
    p.add_argument("--work-dir",type=Path,required=True)
    p.add_argument("--lean",type=Path,required=True)
    p.add_argument("--lean-path",required=True,help="built Mathlib dependency paths ONLY")
    p.add_argument("--jobs",type=int,default=2)
    p.add_argument("--profile",choices=("aca","pa","both"),default="both")
    p.add_argument("--first-order-source",type=Path,help="qualified archive bridge directory (defaults to first-order-source/ beside this script)")
    p.add_argument("--generic-source",type=Path,help="optional staging directory for the public arithmetic-henkin package")
    p.add_argument("--plan",action="store_true")
    p.add_argument("--overlay-manifest",type=Path,help="optional verified source-only staging overlay for local planning")
    args=p.parse_args()
    if args.jobs<1:p.error("--jobs must be positive")
    checked(args.archive,ARCHIVE)
    src={}
    with tarfile.open(args.archive,"r:gz") as a:
        for e in a:
            if e.isfile() and re.fullmatch(r"src/[A-Za-z0-9_]+\.lean",e.name):
                name=Path(e.name).stem
                if name in src:raise RuntimeError("duplicate archive module "+name)
                src[name]=a.extractfile(e).read()
    verify_source_abi(src,args.public_lean)
    # Discover modern module paths in local package roots, not generated objects.
    modern={}
    for f in args.public_lean.rglob("*.lean"):
        rel=f.relative_to(args.public_lean)
        if ".lake" in rel.parts or "tests" in rel.parts:continue
        if rel.parts[0]=="ordinal-analysis-adapters": rel=Path(*rel.parts[2:])
        else:rel=Path(*rel.parts[1:])
        name=modname(rel.as_posix())
        modern.setdefault(name,[]).append(f)
    if args.generic_source:
        for f in args.generic_source.glob("ArithmeticHenkin/**/*.lean"):
            modern[modname(f.relative_to(args.generic_source).as_posix())]=[f]
    if args.overlay_manifest:
        overlay=json.loads(args.overlay_manifest.read_text())
        for row in overlay["files"]:
            if not row["path"].endswith(".lean"):continue
            f=args.overlay_manifest.parent/row["path"]
            checked(f,row["sha256"])
            rel=Path(row["path"])
            rel=Path(*rel.parts[3:]) if rel.parts[1]=="ordinal-analysis-adapters" else Path(*rel.parts[2:])
            modern[modname(rel.as_posix())]=[f]
    for name,old in ALIASES.items():src[name]=f"import {old}\n".encode()
    for path,h in RANK.items():
        data=checked(args.public_lean/"laver-ordinal-mathlib"/path,h)
        if path=="TreeOrdinalInterpretation.lean":
            s=data.decode();i=s.index("theorem positionRank")
            j=s.index("#print axioms mono",i);data=(s[:i]+s[j:]).encode()
        src[modname(path)]=data
    for path,h in PA.items():src[modname(path)]=checked(args.pa_source/path,h)
    here=Path(__file__).resolve().parent
    # Public layout: same directory as original rank proof sources.
    rankdir=here/"selected-arithmetic-rank" if (here/"selected-arithmetic-rank").is_dir() else here
    for f in rankdir.glob("*.lean"):
        if f.stem in src:raise RuntimeError("rank module collision: "+f.stem)
        src[f.stem]=f.read_bytes()
    for name in ("SelectedACAAdmission","SelectedTowerOrder","SelectedTowerCalibration","SelectedOneRank","SelectedRankSupremum","SelectedACADirect","SelectedPADirect","SelectedACASupremum","SelectedPASupremum","SelectedArithmeticCofinality"):
        if name not in src:src[name]=(here/(name+".lean")).read_bytes()
    if args.profile!="aca":
        bridge=args.first_order_source or here/"first-order-source"
        for f in bridge.glob("*.lean"):
            if f.stem in src:raise RuntimeError("first-order bridge collision: "+f.stem)
            src[f.stem]=f.read_bytes()
    chosen={};external=set()
    def visit(name):
        if name in chosen:return
        if name not in src:
            options=modern.get(name,[])
            if not options:
                if name in ("Init","Lean","Std") or name.startswith(("Mathlib.","Lean.")):external.add(name);return
                raise RuntimeError("missing local module: "+name)
            data=options[0].read_bytes()
            if any(f.read_bytes()!=data for f in options[1:]):raise RuntimeError("ambiguous modern module: "+name)
            src[name]=data
        deps={d for line in src[name].decode().splitlines() if line.startswith("import ") for d in line[7:].split("--")[0].split()}
        chosen[name]=deps
        for d in deps:visit(d)
    targets=["SelectedACASupremum"] if args.profile=="aca" else ["SelectedPASupremum"] if args.profile=="pa" else ["SelectedArithmeticCofinality"]
    for target in targets:visit(target)
    deps={n:ds-external for n,ds in chosen.items()}
    # The old Word closure also exports the unrelated WO graph notation.
    # Preserve the modern arithmetic meaning by making its open declaration explicit.
    from functools import lru_cache
    @lru_cache(None)
    def graph_import(n):
        return n in ("ArithmeticCoding.Word","GradedClocks.Internal.ApertureFormula") or any(graph_import(d) for d in deps.get(n,set()))
    for n in chosen:
        if n not in modern or n in ALIASES:continue
        body=src[n].decode()
        if ((n.startswith("OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy.") and n.split(".")[-1] not in ("ScopedRep","WORaw")) or
            ("L2Logic.ACA0.Context" in body and graph_import(n))):
            lines=[]
            for l in body.splitlines(keepends=True):
                if l.startswith("open ") and "Aperture.Bridge" in l and "hiding graph" not in l:
                    parts=l.rstrip().split();parts.remove("Aperture.Bridge")
                    if len(parts)>1:lines.append(" ".join(parts)+"\n")
                    lines.append("open Aperture.Bridge hiding graph\n")
                else:lines.append(l)
            src[n]="".join(lines).encode()
    digest=sha256("\n".join(n+" "+sha256(src[n]).hexdigest() for n in sorted(chosen)).encode()).hexdigest()
    print("Combined exact local module closure:",len(chosen),"external",len(external),"source digest",digest,flush=True)
    if args.plan:return
    work=args.work_dir.resolve();work.mkdir(parents=True,exist_ok=True)
    if any(work.iterdir()):raise RuntimeError("work-dir must be empty")
    lean=args.lean.resolve()
    version=run([str(lean),"--version"],check=True,capture_output=True,text=True).stdout
    if "version 4.36.0" not in version or "611c117" not in version:raise RuntimeError(version)
    def path(n):return work.joinpath(*n.split(".")).with_suffix(".lean")
    for n in chosen:
        f=path(n);f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(src[n])
    env=dict(os.environ,LEAN_PATH=str(work)+":"+args.lean_path)
    def compile(n):
        f=path(n)
        h=run([str(lean),"-t0","-j1","-DElab.async=false","-s262144","-DwarningAsError=true","-o",str(f.with_suffix(".olean")),str(f)],env=env,cwd=work,stdout=PIPE,stderr=STDOUT,text=True)
        f.with_suffix(".log").write_text(h.stdout)
        if h.returncode or "sorryAx" in h.stdout:raise RuntimeError(n+"\n"+h.stdout)
        if n in targets:print(h.stdout,flush=True)
        return n
    pending=set(chosen);done=set();jobs={}
    with ThreadPoolExecutor(max_workers=args.jobs) as ex:
        while pending or jobs:
            for n in sorted(pending):
                if len(jobs)>=args.jobs:break
                if deps[n]<=done:pending.remove(n);jobs[ex.submit(compile,n)]=n
            if not jobs:raise RuntimeError("dependency cycle")
            ready,_=wait(jobs,return_when=FIRST_COMPLETED)
            for j in ready:
                jobs.pop(j);done.add(j.result())
                if len(done)%25==0:print(len(done),"passed",flush=True)
    print("EXIT0",len(done),"modules",flush=True)

if __name__=="__main__":main()
