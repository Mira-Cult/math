#!/usr/bin/env python3
"""Exact source import-closure compilation, reuse existing checked oleans.
No axioms, no stubs; every new module is compiled with warnings as errors.
Stop on the first actual failure to preserve the diagnostic and disk.
"""
import pathlib,os,sys,subprocess,concurrent.futures,heapq,time,json,hashlib,re
base=pathlib.Path(__file__).resolve().parent;src=base/'src';out=base/'build';out.mkdir(exist_ok=True)
manifest=json.loads((base/'manifest.json').read_text())
for f in manifest['modules']:
 p=base/f['path']
 if hashlib.sha256(p.read_bytes()).hexdigest()!=f['sha256']:raise RuntimeError(f"source digest mismatch: {p}")
if {str(p.relative_to(base)) for p in src.rglob('*.lean')} != {f['path'] for f in manifest['modules']}:raise RuntimeError('source tree differs from manifest')
lean=os.environ.get('LEAN','lean')
version=subprocess.check_output([str(lean),'--version'],text=True)
print(version,flush=True)
if manifest['toolchain_revision'] not in version:raise RuntimeError('wrong Lean toolchain revision')
logs=base/'logs';logs.mkdir(exist_ok=True)
env=dict(os.environ,LEAN_PATH=str(out))
workers=int(os.environ.get('STOCK_JOBS','3'))
maxmem=int(os.environ.get('STOCK_MEM','2100'))
roots=manifest['roots']
if any(out.rglob('*.olean')) and '--resume' not in sys.argv:raise RuntimeError('build directory is not empty; remove it for a fresh replay, or use --resume only with verified same manifest')
def rel(name):return pathlib.Path(*name.split('.'))
def ole(n):return out/rel(n).with_suffix('.olean')
def file(n):return src/rel(n).with_suffix('.lean')
def deps(n):
 return [x for l in file(n).read_text().splitlines() if re.match(r'^(?:public |private )?import\b',l) for x in re.sub(r'^(?:public |private )?import\s+(?:all\s+)?','',l).split('--')[0].split()]
need={};prev=set()
def visit(n):
 if n in need or n in prev:return
 if (ole(n).exists() and (logs/f'{n}.log').exists()) or n.split('.')[0] in ('Lean','Std','Init'):
  prev.add(n);return
 if not file(n).exists():raise RuntimeError(f'Missing source {n}')
 need[n]=deps(n)
 for m in need[n]:visit(m)
for r in roots:visit(r)
print(f'New modules {len(need)}, reused/external boundaries {len(prev)}',flush=True)
if '--resume' not in sys.argv and len(need)!=len(manifest['modules']):raise RuntimeError('fresh closure mismatch')
# Prefer small ready sources for progress, but long dependency chains get a boost.
children={n:[] for n in need};degree={n:sum(m in need for m in ds) for n,ds in need.items()}
for n,ds in need.items():
 for m in ds:
  if m in need:children[m].append(n)
height={}
def depth(n):
 if n not in height:height[n]=1+max([0]+[depth(m) for m in children[n]])
 return height[n]
ready=[(-depth(n),n) for n,v in degree.items() if v==0];heapq.heapify(ready)
start=time.monotonic();done=0

def compile_one(n,mem=maxmem):
 f=file(n);dst=ole(n);dst.parent.mkdir(parents=True,exist_ok=True)
 log=logs/f'{n}.log';t0=time.monotonic()
 with log.open('w') as o:
  p=subprocess.run([str(lean),'-j1',f'-M{mem}','-DwarningAsError=true','-o',str(dst),str(f)],env=env,cwd=src,stdout=o,stderr=subprocess.STDOUT)
 return n,p.returncode,time.monotonic()-t0,log

failed=[]
retry=[]
with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
 futures={}
 while futures or ready or retry:
  while ready and len(futures)<workers and not failed and not retry:
   _,n=heapq.heappop(ready);futures[ex.submit(compile_one,n)]=n
  if not futures and retry and not failed:
   n=retry.pop(0);print(f'SERIAL HIGH-MEMORY RETRY {n}',flush=True)
   _,ec,secs,log=compile_one(n,5000)
   if ec:
    failed.append(n);print(f'FAIL RETRY {n} rc={ec} {secs:.2f}s',flush=True);print(log.read_text()[-12000:],flush=True)
   else:
    done+=1;print(f'PASS RETRY [{done}/{len(need)}] {n} {secs:.2f}s',flush=True)
    for m in children[n]:
     degree[m]-=1
     if degree[m]==0:heapq.heappush(ready,(-depth(m),m))
   continue
  if not futures:break
  completed,_=concurrent.futures.wait(futures,return_when=concurrent.futures.FIRST_COMPLETED)
  for fut in completed:
   del futures[fut];n,ec,secs,log=fut.result()
   if ec:
    err=log.read_text()
    if 'excessive memory consumption' in err:
     retry.append(n);print(f'MEMORY LIMIT {n} rc={ec} {secs:.2f}s; will retry serially',flush=True)
     log.rename(log.with_suffix('.memory-limit.log'))
    else:
     failed.append(n); print(f'FAIL {n} rc={ec} {secs:.2f}s',flush=True);print(err[-12000:],flush=True)
   else:
    done+=1
    print(f'PASS [{done}/{len(need)}] {n} {secs:.2f}s',flush=True)
    for m in children[n]:
     degree[m]-=1
     if degree[m]==0:heapq.heappush(ready,(-depth(m),m))
print(f'Completion: {done}/{len(need)} new modules; elapsed {time.monotonic()-start:.1f}s; failures {failed}',flush=True)
sys.exit(1 if failed or done!=len(need) else 0)
