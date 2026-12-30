#!/usr/bin/env python3
"""Verify actual outputs of the pinned cold source build, then check their joint import.
Never count a staged source or an .olean without a successful replay log as a proof.
"""
import hashlib,json,os,re,subprocess
from pathlib import Path
base=Path(__file__).resolve().parent
manifest=json.loads((base/'manifest.json').read_text());files={x['module']:x for x in manifest['modules']};n=len(files)
replay=(base/'replay.log').read_text()
reuse=base/'verified-reuse.json'
if reuse.is_file():
 info=json.loads(reuse.read_text());reused=set(info['reused_modules']);rebuilt=set(info['rebuild_modules']);assert reused.isdisjoint(rebuilt) and reused|rebuilt==set(files)
 original=base.parent/'replay.log';assert hashlib.sha256(original.read_bytes()).hexdigest()==info['source_replay_sha256']
 original_passes=re.findall(r'^PASS(?: RETRY)? \[\d+/\d+\] (\S+) ',original.read_text(),re.M)
 assert reused<=set(original_passes)
 expected=rebuilt
else:expected=set(files);reused=set()
assert f'New modules {len(expected)},' in replay,'missing expected replay start'
passed=re.findall(r'^PASS(?: RETRY)? \[\d+/\d+\] (\S+) ',replay,re.M)
assert set(passed)==expected and len(passed)==len(expected),(len(passed),len(set(passed)),len(expected))
assert re.search(rf'^Completion: {len(expected)}/{len(expected)} new modules; .*failures \[\]$',replay,re.M),'missing successful completion'
allowed={'propext','Quot.sound','Classical.choice'}; axioms=set();reports=0;empty=0;missing=[];shortened_reports=set()
for name,item in files.items():
 src=base/item['path'];p=base/'build'/Path(*name.split('.')).with_suffix('.olean');log=base/'logs'/(name+'.log')
 assert hashlib.sha256(src.read_bytes()).hexdigest()==item['sha256'],name
 assert p.is_file() and log.is_file(),name
 t=log.read_text()
 assert not re.search(r'\berror:|\bwarning:',t),name
 for decl,raw in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",t,flags=re.S):
  reports+=1; names={x.strip() for x in raw.split(',') if x.strip()}
  if 'choice' in names:
   shortened_reports.add(decl);names.remove('choice')
  axioms.update(names)
 empty+=t.count('does not depend on any axioms')
assert axioms<=allowed,axioms
upper=(base/'logs'/'NativeUpperDependencyAudit.log').read_text()
for endpoint in ['hRootStock','rawHistoricalRootStock']:
 pat=rf'root=NativeLongAsk\.FinitePlan\.Numeric\.{endpoint}\n[\s\S]*?missingReferences=#\[\] unexpectedUnavailableBodies=#\[\]\naxioms=#\[([^\]]*)\]\nforbiddenPaths=#\[\]'
 match=re.search(pat,upper);assert match,endpoint
 assert {x.strip() for x in match.group(1).split(',') if x.strip()}<=allowed,match.group(1)
assert 'positive-control: theorem value includes True.intro' in upper
assert 'forbidden-named declarations in imported environment=[]' in upper
orig=(base/'logs'/'GraphMarkerOriginalAudit.log').read_text()
assert 'originalIntrinsicDescent' in orig and 'rootlessIntrinsicFormula' in orig and 'Derives plain []' in orig
# A single combined import catches any joint-environment collisions not exposed by
# the separately checked, independently audited theorem roots.
combined=base/'CurrentReleaseAudit.lean';combined.write_text('\n'.join('import '+x for x in manifest['roots'])+'\n\n#check NativeLongAsk.FinitePlan.Numeric.hRootStock\n#check NativeLongAsk.FinitePlan.Numeric.rawHistoricalRootStock\n#check Aperture.MarkerAddress.Graph.OriginalDirect.originalIntrinsicDescent\n#print axioms NativeLongAsk.FinitePlan.Numeric.hRootStock\n#print axioms NativeLongAsk.FinitePlan.Numeric.rawHistoricalRootStock\n#print axioms Aperture.MarkerAddress.Graph.OriginalDirect.originalIntrinsicDescent\n'+'\n#check OrdinalAnalysisAdapters.Laver.intrinsicWF\n#print axioms OrdinalAnalysisAdapters.Laver.intrinsicWF\n#print axioms OrdinalAnalysisAdapters.Laver.typedUpper\n#print axioms OrdinalAnalysisAdapters.Laver.rawUpper\n#print axioms OrdinalAnalysisAdapters.Laver.originalDescent\n'+'\nset_option pp.fullNames true\n'+'\n'.join('#print axioms '+decl for decl in sorted(shortened_reports))+'\n')
lean=os.getenv('LEAN','lean');env=dict(os.environ,LEAN_PATH=str(base/'build'))
version=subprocess.check_output([lean,'--version'],text=True).strip();assert manifest['toolchain_revision'] in version
with (base/'combined-audit.log').open('w') as f:
 r=subprocess.run([lean,'-j1','-M5000','-DwarningAsError=true',str(combined.name)],cwd=base,env=env,stdout=f,stderr=subprocess.STDOUT)
assert r.returncode==0,(base/'combined-audit.log').read_text()[-5000:]
t=(base/'combined-audit.log').read_text();assert not re.search(r'\berror:|\bwarning:',t)
combined_reports=re.findall(r'depends on axioms: \[([^\]]*)\]',t,flags=re.S);assert len(combined_reports)==7+len(shortened_reports),(len(combined_reports),len(shortened_reports))
for a in combined_reports:
 names={x.strip() for x in a.split(',') if x.strip()};assert names<=allowed,a;axioms.update(names)
receipt={'toolchain':version,'modules':n,'unchanged_modules_reused_from_fresh_source_replay':len(reused),'changed_reverse_closure_replayed':len(expected),'roots':len(manifest['roots']),'module_axiom_reports':reports,'axiom_free_reports':empty,'axioms':sorted(axioms),'combined_axiom_reports':len(combined_reports),'shortened_axiom_reports_rechecked_with_full_names':len(shortened_reports),'manifest_digest':hashlib.sha256((base/'manifest.json').read_bytes()).hexdigest(),'replay_log_digest':hashlib.sha256((base/'replay.log').read_bytes()).hexdigest(),'combined_audit_digest':hashlib.sha256((base/'combined-audit.log').read_bytes()).hexdigest(),'source_sha256_verified':True,'joint_import_verified':True}
(base/'release-replay-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt,indent=2))
