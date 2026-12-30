#!/usr/bin/env python3
"""Check the source ownership and independence of the published package boundary."""
from pathlib import Path
import hashlib,json,re,tomllib
HERE=Path(__file__).resolve().parent
LIBS=HERE.parent.parent
manifest=json.loads((HERE/'manifest.json').read_text())
plan=json.loads((HERE/'package-plan.json').read_text())
owners={}
for package in plan['packages']:
    for n in package['modules']:
        assert n not in owners,n
        owners[n]=package['package']
modules={f['module']:f for f in manifest['modules']}
assert set(owners)==set(modules)
imports={}
for n,f in modules.items():
    p=LIBS/owners[n]/Path(*n.split('.')).with_suffix('.lean')
    data=p.read_bytes()
    assert hashlib.sha256(data).hexdigest()==f['sha256'],n
    imports[n]=[x for line in data.decode().splitlines()
                if re.match(r'^(?:public |private )?import\b',line)
                for x in re.sub(r'^(?:public |private )?import\s+(?:all\s+)?','',line).split('--')[0].split()
                if x.split('.')[0] not in ('Lean','Std','Init')]
    assert set(imports[n])<=owners.keys(),(n,imports[n])
actual_deps={p['package']:set() for p in plan['packages']}
for n,ds in imports.items():
    actual_deps[owners[n]].update(owners[d] for d in ds if owners[d]!=owners[n])
for package in plan['packages']:
    n=package['package']
    assert actual_deps[n]==set(package['dependencies']),n
    config=tomllib.loads((LIBS/n/'lakefile.toml').read_text())
    direct={(LIBS/n/d['path']).resolve() for d in config.get('require',[]) if 'path' in d}
    assert {(LIBS/d).resolve() for d in actual_deps[n]}<=direct,n
assert actual_deps['laver-algebras']=={'well-founded-ranks'}
for n in ('well-founded-ranks','ordinal-analysis','typed-query-calculus'):
    assert not actual_deps[n],n
    assert not tomllib.loads((LIBS/n/'lakefile.toml').read_text()).get('require'),n
core_config=tomllib.loads((LIBS/'laver-algebras/lakefile.toml').read_text())
assert {d['name'] for d in core_config['require']}=={'well_founded_ranks'}
assert actual_deps['ordinal-analysis-adapters/laver-436']=={'laver-algebras','laver-arithmetic-bridge','ordinal-analysis'}
seen=set()
def visit(n):
    if n in seen:return
    seen.add(n)
    for d in imports[n]: visit(d)
for n in manifest['roots']:visit(n)
assert seen==set(modules),set(modules)-seen
adapter=LIBS/'ordinal-analysis-adapters/laver-436/LaverOrdinalAnalysisAdapter.lean'
print(json.dumps({'modules':len(modules),'roots':len(manifest['roots']),'packages':len(actual_deps),
                  'intrinsic_modules':len([n for n in owners if owners[n]=='laver-algebras']),
                  'intrinsic_local_dependencies':sorted(actual_deps['laver-algebras']),
                  'adapter_lines':len(adapter.read_text().splitlines()),
                  'source_payloads_verified':True,'package_import_edges_verified':True,
                  'intrinsic_independent_of_arithmetic':True},indent=2))
