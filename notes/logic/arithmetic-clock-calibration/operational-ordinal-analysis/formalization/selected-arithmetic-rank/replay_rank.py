#!/usr/bin/env python3
"""Strict replay in an isolated archive ABI; reuse public InfinitaryTyped sources.

The historical arithmetic compiler uses flat modules. Do not add modern
GradedClocks or LaverOrdinal packages to LEAN_PATH, as they duplicate its
namespace; provide Mathlib/dependency object paths and the generic
OrdinalAnalysis package only. No Git operations are performed.
"""
from argparse import ArgumentParser
from pathlib import Path
from subprocess import run, PIPE, STDOUT
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from hashlib import sha256
import os, re, tarfile

ARCHIVE="73d22b1baf7654437c5b51d93331587966e22f94d35a08071a21dba2e7c64274"
RANK_SOURCES={
 "TreeOrdinalInterpretation.lean":"e7d87b7e607950ee9f804f411be42bd26b3210bb6e048c054982868c8fcf1afa",
 "InfinitaryTyped/Syntax.lean":"9494b9448fed19101676f3cce2ca90dc82fe5a77ee0237ec063a7e042ee934dc",
 "InfinitaryTyped/Rank.lean":"75182c0934c319aae98d897caf01e36aaccbcf122ce98310f86acdd733c8c663",
 "InfinitaryTyped/Normalize.lean":"ce8a6fd0aa58fe97cd66457228f236221eb5b80f8d6610de4c0cdba2da88dc7d",
 "InfinitaryTyped/Bound.lean":"b0313c40baa91398ed3dc62498ead293bf5047950a109e127a1342c4f8eb70a4",
}
PA_SOURCES={
 "PAStockImport.lean":"bd1edee8a20ec219af2190876a7afcb59d03525099820c7098d8cc49ead544ae",
 "PAStockReader.lean":"7b034c7afb82f80b1cce3c455cafe466e5cbc9131cef1b9bf35d292e0efd60c7",
 "PAStockSource.lean":"ca90b0085ef4f0ad27fd171bd4677cb6452cc31f42ded2796f8f58f571255f60",
 "PAStockTransport.lean":"33b3038ea5c47fd64ee49437c20066bfd92772e0b655f336c87002841f6ff05a",
}
def checked(path,digest):
    data=path.read_bytes()
    if sha256(data).hexdigest()!=digest: raise RuntimeError(f"unexpected source bytes: {path}")
    return data

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("--archive",type=Path,required=True)
    p.add_argument("--pa-source",type=Path,required=True)
    p.add_argument("--rank-source",type=Path,required=True)
    p.add_argument("--work-dir",type=Path,required=True,help="new empty build folder")
    p.add_argument("--lean",type=Path,required=True)
    p.add_argument("--lean-path",required=True,help="colon-separated built Mathlib dependency and generic OrdinalAnalysis paths")
    p.add_argument("--jobs",type=int,default=2)
    p.add_argument("--plan",action="store_true")
    args=p.parse_args()
    if args.jobs<1: p.error("--jobs must be positive")
    checked(args.archive,ARCHIVE)
    src={}
    with tarfile.open(args.archive,"r:gz") as archive:
        for entry in archive:
            if entry.isfile() and re.fullmatch(r"src/[A-Za-z0-9_]+\.lean",entry.name):
                name=Path(entry.name).stem
                if name in src: raise RuntimeError(f"duplicate module {name}")
                src[name]=archive.extractfile(entry).read()
    for name,digest in PA_SOURCES.items():
        src[Path(name).stem]=checked(args.pa_source/name,digest)
    for name,digest in RANK_SOURCES.items():
        data=checked(args.rank_source/name,digest)
        if name=="TreeOrdinalInterpretation.lean":
            # The legacy Descent.Order has check/descent but no modern rootless
            # position API. Preserve rank, mono, segment and descent theorems
            # byte for byte, deleting only the unrelated modern position result.
            text=data.decode()
            start=text.index("theorem positionRank")
            end=text.index("#print axioms mono",start)
            data=(text[:start]+text[end:]).encode()
        src[name.removesuffix(".lean").replace("/",".")]=data
    src["GradedClocks.Internal.ApertureOrder"]=b"import ApertureDescent\n"
    here=Path(__file__).resolve().parent
    roots=[]
    for f in here.glob("*.lean"):
        if f.stem in src: raise RuntimeError(f"module collision {f.stem}")
        src[f.stem]=f.read_bytes();roots.append(f.stem)
    deps={n:{d for line in data.decode().splitlines() if line.startswith("import ") for d in line.split("--")[0].split()[1:] if d in src} for n,data in src.items()}
    chosen=set()
    def visit(n):
        if n not in chosen:
            chosen.add(n)
            for d in deps[n]:visit(d)
    for r in roots:visit(r)
    print("Exact selected closure:",len(chosen),"modules",flush=True)
    if args.plan:return
    lean=args.lean.resolve()
    ver=run([str(lean),"--version"],check=True,capture_output=True,text=True).stdout
    if "version 4.36.0" not in ver or "611c117" not in ver:raise RuntimeError(ver)
    work=args.work_dir.resolve();work.mkdir(parents=True,exist_ok=True)
    if any(work.iterdir()):raise RuntimeError("work-dir must be empty")
    def path(n):return work.joinpath(*n.split(".")).with_suffix(".lean")
    for n in chosen:
        f=path(n);f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(src[n])
    env=dict(os.environ,LEAN_PATH=str(work)+":"+args.lean_path)
    def compile(n):
        f=path(n)
        res=run([str(lean),"-t0","-j1","-DElab.async=false","-s262144","-DwarningAsError=true","-o",str(f.with_suffix(".olean")),str(f)],
            cwd=work,env=env,stdout=PIPE,stderr=STDOUT,text=True)
        f.with_suffix(".log").write_text(res.stdout)
        if res.returncode or "sorryAx" in res.stdout:raise RuntimeError(n+"\n"+res.stdout)
        if n in roots:print(n+"\n"+res.stdout,flush=True)
        return n
    pending=set(chosen);finished=set();jobs={}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while pending or jobs:
            for n in sorted(pending):
                if len(jobs)>=args.jobs:break
                if deps[n]<=finished:pending.remove(n);jobs[pool.submit(compile,n)]=n
            if not jobs:raise RuntimeError("dependency cycle")
            ready,_=wait(jobs,return_when=FIRST_COMPLETED)
            for job in ready:
                jobs.pop(job);finished.add(job.result())
                if len(finished)%25==0:print(len(finished),"modules passed",flush=True)
    print("EXIT0",len(finished),"modules")
if __name__=="__main__":main()
