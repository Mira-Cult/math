#!/usr/bin/env python3
"""Check the source-only archive and optionally replay on pinned Lean 4.36.0."""
import argparse, hashlib, json, os, re, shutil, subprocess, tempfile
from graphlib import TopologicalSorter
from pathlib import Path

HERE=Path(__file__).resolve().parent
COMMIT="611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
ROOTS=["StockSponsor.Live.AtlasLocal.AllStock29Numeric.threeWayDomain",
       "StockSponsor.Live.AtlasLocal.AllStock29Numeric.allStockPacketExact",
       "StockSponsor.Live.Gate.Numeric.barePfAllStock29PrefixExact",
       "StockSponsor.Live.Gate.Numeric.barePfAllStock29Refuses",
       "StockSponsor.Live.Gate.Numeric.recoveredAllStock29PrefixExact"]
MODULES=["StockSponsorLiveAtlasAllStock29NumericCoverage",
         "StockSponsorLiveGateBarePfAllStock29Prefix",
         "StockSponsorLiveGateRecoveredAllStock29Prefix"]

def clean(src):
    """Remove nested Lean block comments, line comments and quoted strings,
    retaining newlines. This is used solely to parse the initial module header."""
    out=[];i=0;depth=0;in_string=False
    while i<len(src):
        if depth:
            if src.startswith('/-', i): depth+=1;out.extend('  ');i+=2
            elif src.startswith('-/',i):depth-=1;out.extend('  ');i+=2
            else:out.append('\n' if src[i]=='\n' else ' ');i+=1
        elif in_string:
            if src[i]=='\\' and i+1<len(src):out.extend('  ');i+=2
            elif src[i]=='"':in_string=False;out.append(' ');i+=1
            else:out.append('\n' if src[i]=='\n' else ' ');i+=1
        elif src.startswith('/-',i):depth=1;out.extend('  ');i+=2
        elif src.startswith('--',i):
            j=src.find('\n',i);j=len(src) if j<0 else j
            out.extend(' '*(j-i));i=j
        elif src[i]=='"':in_string=True;out.append(' ');i+=1
        else:out.append(src[i]);i+=1
    return ''.join(out)

def imports(src):
    ds=[]
    for line in clean(src).splitlines():
        line=line.strip()
        if not line or line in ('prelude','module'):continue
        m=re.fullmatch(r'(?:public\s+)?import\s+([A-Za-z0-9_.]+)',line)
        if not m:break
        dep=m.group(1)
        if dep.split('.')[0] not in ('Lean','Std','Init'):ds.append(dep)
    return ds

def check():
    expected={}
    for line in (HERE/'sources.sha256').read_text().splitlines():
        digest,relative=line.split(maxsplit=1)
        path=HERE/relative
        assert path.parent==HERE/'src' and path.suffix=='.lean'
        b=path.read_bytes()
        assert hashlib.sha256(b).hexdigest()==digest,relative
        expected[path.stem]=imports(b.decode())
    assert len(expected)==1609
    assert set(p.stem for p in (HERE/'src').glob('*.lean'))==set(expected)
    reached=set()
    def walk(n):
        if n in reached:return
        assert n in expected,('missing import',n)
        reached.add(n)
        for d in expected[n]:walk(d)
    for n in MODULES:walk(n)
    assert reached==set(expected),('extra sources',set(expected)-reached)
    order=list(TopologicalSorter(expected).static_order())
    print('PASS source bytes and actual import closure:',len(expected),'modules')
    return order

def replay(order):
    if subprocess.check_output(['lean','--githash'],text=True).strip()!=COMMIT:
        raise RuntimeError('Wrong Lean compiler; require '+COMMIT)
    with tempfile.TemporaryDirectory(prefix='source29-replay-') as folder:
        env=dict(os.environ,LEAN_PATH=folder)
        for n in order:
            shutil.copyfile(HERE/'src'/(n+'.lean'),Path(folder)/(n+'.lean'))
        reject=re.compile(r'\b(sorryAx|Lean\.ofReduceBool|Lean\.ofReduceNat)\b')
        for i,n in enumerate(order,1):
            p=subprocess.run(['lean','--trust=0','-j1','-s524288','-DElab.async=false',
                              '-M6000','-DwarningAsError=true','-o',n+'.olean',n+'.lean'],
                              cwd=folder,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if p.returncode or reject.search(p.stdout):
                raise RuntimeError(n+' failed:\n'+p.stdout)
            print(f'[{i}/{len(order)}] {n}',flush=True)
        audit=''.join('import '+n+'\n' for n in MODULES)
        audit+='\n'+''.join('#check @'+n+'\n#print axioms '+n+'\n' for n in ROOTS)
        (Path(folder)/'PaperSource29.lean').write_text(audit)
        p=subprocess.run(['lean','--trust=0','-j1','-DElab.async=false',
                          '-DwarningAsError=true','PaperSource29.lean'],cwd=folder,
                         env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(p.stdout)
        if p.returncode or reject.search(p.stdout):raise RuntimeError('Root audit failed')
        for n in ROOTS:
            pattern=r"'"+re.escape(n)+r"' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)"
            found=re.findall(pattern,p.stdout,re.S)
            if not found:raise RuntimeError('Missing root axiom audit: '+n)
            for names in found:
                if set(a.strip() for a in names.split(',') if a.strip())-{'propext','Classical.choice','Quot.sound','choice'}:
                    raise RuntimeError('Unexpected root axiom: '+names)
        print('PASS strict replay and five root audits')

if __name__=='__main__':
    ap=argparse.ArgumentParser(__doc__);ap.add_argument('--replay',action='store_true');a=ap.parse_args()
    order=check()
    if a.replay: replay(order)
