"""Check the 60 theorem export. LEAN_PATH must supply the freshly
replayed supplemental oleans and their native dependency directory.
Expects leanexport, lean4lean, nanoda_bin on PATH."""
from pathlib import Path
import subprocess, json, sys, hashlib, os, re, time
HERE=Path(__file__).resolve().parent
roots=tuple((HERE/'roots.txt').read_text().splitlines())
if len(set(roots))!=2: raise SystemExit('Expected exactly 2 named roots')
target=Path('closure.ndjson').resolve()
allowed={'propext','Classical.choice','Quot.sound'}
env=dict(os.environ,LEAN_NUM_THREADS='1')
def emit():
    with open(target,'wb') as f, open('export.log','wb') as g:
        subprocess.run(['leanexport','RichStockExport','--',*roots],env=env,check=True,stdout=f,stderr=g)
    if Path('export.log').stat().st_size: raise SystemExit('Export diagnostic (export.log)')
def inspect():
    names={0:''};thms=set();ax=set();dg=hashlib.sha256()
    with open(target,'rb') as f:
        for line in f:
            dg.update(line)
            o=json.loads(line)
            if 'meta' in o: print(o['meta'])
            if 'in' in o:
                n=o.get('str',o.get('num'))
                k=names[n['pre']]
                names[o['in']]=(k+'.' if k else '')+str(n.get('str',n.get('i')))
            if 'thm' in o: thms.add(names[o['thm']['name']])
            if 'axiom' in o: ax.add(names[o['axiom']['name']])
    if set(roots)-thms: raise SystemExit(f'Unexported roots {set(roots)-thms}')
    if ax-allowed: raise SystemExit(f'Unexpected axioms {ax-allowed}')
    print(f'SHA256 {dg.hexdigest()}  {len(roots)} roots  {len(thms)} theorem records  axioms {sorted(ax)}',flush=True)
def check(which):
    if which=='nanoda_bin':
        opt=dict(export_file_path=str(target),use_stdin=False,permitted_axioms=sorted(allowed),unpermitted_axiom_hard_error=True,nat_extension=True,string_extension=True,num_threads=1,print_success_message=True,pp_to_stdout=True)
        Path('nanoda.json').write_text(json.dumps(opt))
        args=['nanoda.json'];success=r'Checked [1-9]\d* declarations with no errors'
    elif which=='lean4lean':
        args=['--import',str(target)];success=r'checked [1-9]\d* declarations'
    elif which=='con-ron':
        args=['--verified','--jobs=1',str(target)];success=r'accepted [1-9]\d* declarations \(--verified\)'
    else: raise SystemExit(f'Unsupported {which}')
    log=Path(which+'.log')
    t=time.monotonic()
    with log.open('wb') as f: subprocess.run([which,*args],env=env,check=True,stdout=f,stderr=subprocess.STDOUT)
    result=log.read_text(errors='replace')
    if 'PANIC' in result or not re.search(success,result): raise SystemExit('No unambiguous acceptance for '+which)
    print(f'{which}: PASS ({time.monotonic()-t:.1f}s) {result[-300:]}',flush=True)
for op in (sys.argv[1:] or ['emit','inspect','lean4lean','nanoda_bin']):
    if op=='emit':emit()
    elif op=='inspect':inspect()
    else:check(op)
