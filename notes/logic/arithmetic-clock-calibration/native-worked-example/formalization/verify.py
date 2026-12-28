#!/usr/bin/env python3
# Verify exact source and import order, optionally run a fresh strict Lean build.
import argparse,csv,hashlib,os,pathlib,subprocess
p=argparse.ArgumentParser()
p.add_argument('--verify-only',action='store_true')
p.add_argument('--lean',default='lean')
p.add_argument('--build')
p.add_argument('--eval',action='store_true',help='after build run the small finite examples')
a=p.parse_args()
base=pathlib.Path(__file__).resolve().parent
rows=list(csv.DictReader((base/'SOURCE-MANIFEST.tsv').open(),delimiter='\t'))
done={'Init','Lean','Init.Data.List.Sort.Lemmas'}
assert len(rows)==448 and len({r['module'] for r in rows})==448
for row in rows:
    name=row['module'];source=base/'src'/(name+'.lean')
    b=source.read_bytes();assert hashlib.sha256(b).hexdigest()==row['sha256'],name
    for l in b.decode('utf8').splitlines():
        if l.startswith('import '): assert set(l.split()[1:])<=done,(name,l)
    done.add(name)
print('PASS: 448 exact source hashes and import order',flush=True)
if a.verify_only: raise SystemExit(0)
if not a.build: p.error('--build is required for replay')
version=subprocess.check_output([a.lean,'--version'],text=True)
assert 'version 4.36.0' in version and '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in version,version
build=pathlib.Path(a.build).resolve();build.mkdir(parents=True,exist_ok=False)
env=os.environ.copy();env['LEAN_PATH']=str(build)
for i,row in enumerate(rows,1):
    m=row['module'];source=base/'src'/(m+'.lean')
    print(str(i)+'/'+str(len(rows)),m,flush=True)
    subprocess.run([a.lean,'--trust=0','-DwarningAsError=true','-o',str(build/(m+'.olean')),str(source)],cwd=source.parent,env=env,check=True)
if a.eval:
    for m in ['LaverNativeNestedEigenEval','LaverNativeLivePostorderEval','LaverNativeFiniteAcceptanceEval']:
        subprocess.run([a.lean,'--trust=0','-DwarningAsError=true','--run',str(base/'src'/(m+'.lean'))],cwd=base/'src',env=env,check=True)
