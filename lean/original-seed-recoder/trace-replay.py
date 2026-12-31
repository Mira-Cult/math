#!/usr/bin/env python3
"""Verify modern namespaced closure against exact source manifest, then build."""
from pathlib import Path
import os,re,subprocess,sys,tempfile
here=Path(__file__).resolve().parent
root=Path(sys.argv[1]).resolve()/'lean'
names={'OriginalSeedRecoder':'original-seed-recoder','PRALogic':'pra-logic',
       'ArithmeticCoding':'arithmetic-coding','LogicCommon':'logic-common',
       'GradedClocks':'graded-clocks','PrimitiveDescent':'primitive-descent',
       'ArithmeticCalculus':'arithmetic-calculus','ArithmeticSemantics':'arithmetic-semantics',
       'FiniteOrderAnalysis':'finite-order-analysis','WellFoundedRanks':'well-founded-ranks'}
lean=os.environ.get('LEAN_BIN','lean')
version=subprocess.check_output([lean,'--version'],text=True)
assert '4.36.0' in version and '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in version,version
sources={}
for line in (here/'TRACE-GIT-BLOBS').read_text().splitlines():
    sha,rel=line.split()
    p=root/names[rel.split('/')[0]]/rel
    assert subprocess.check_output(['git','hash-object',str(p)],text=True).strip()==sha,rel
    sources[rel[:-5].replace('/','.')]=p
assert len(sources)==84
for m in ['GeneratedWords','AppendWords','TraceReduction']:
    rel=f'OriginalSeedRecoder/Arithmetic/{m}.lean'
    sources[rel[:-5].replace('/','.')]=here/rel
seen,order=set(),[]
def rec(n):
    if n in seen:return
    if n not in sources:
        assert n.split('.')[0] in ['Init','Std','Lean','Lake'],n
        return
    seen.add(n)
    for line in sources[n].read_text().splitlines():
        if line.startswith('import '):
            for x in line[7:].split():rec(x)
    order.append(n)
rec('OriginalSeedRecoder.Arithmetic.TraceReduction')
assert len(order)==87,len(order)
with tempfile.TemporaryDirectory() as tmp:
    out=Path(tmp)
    env=os.environ|{'LEAN_PATH':str(out)}
    for n in order:
        target=out/(n.replace('.','/')+'.olean');target.parent.mkdir(parents=True,exist_ok=True)
        p=subprocess.run([lean,'-j1','-M1800','-DElab.async=false','-DwarningAsError=true',
            '-o',str(target),str(sources[n])],cwd=sources[n].parent,env=env,
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        print(p.stdout,end='');p.check_returncode()
        for row in re.findall(r'depends on axioms: \[([^]]*)\]',p.stdout):
            assert set(x.strip() for x in row.split(',') if x.strip()) <= {
                'propext','Classical.choice','Quot.sound'}, (n,row)
        print(n,'PASS',flush=True)
