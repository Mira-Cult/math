#!/usr/bin/env python3
"""Verify anthology page text, original links, additional in-volume links,
navigation and supplement citations for the actual edition."""
import json,re,hashlib,argparse
from collections import Counter
from pathlib import Path
import fitz
P=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument('--edition-url',default='https://github.com/Mira-Cult/math/blob/main/notes/logic/arithmetic-clock-calibration/ordinal-analysis-edition')
args=parser.parse_args()
R=json.loads((P/'render-receipt.json').read_text())
D=fitz.open(P/'ordinal-analysis-research-edition.pdf')
def sha(p): return hashlib.sha256((P/p).read_bytes()).hexdigest()
assert len(D)==R['pages'] and sha('ordinal-analysis-research-edition.pdf')==R['pdf_sha256']
for name,h in R['source_sha256'].items():assert sha(name)==h,name
def alinks(page,offset=0):
 c=Counter()
 for l in page.get_links():
  if l['kind']==fitz.LINK_URI:c['uri',l['uri']]+=1
  elif l['kind'] in [fitz.LINK_GOTO,fitz.LINK_NAMED] and l.get('page',-1)>=0:c['goto',l['page']+offset]+=1
  else:raise ValueError((page.number,l))
 return c
roster=[{'article':'intro','title':'A Game That Measures Arithmetic','page':3,'pages':R['guide_pages'],'pdf':'frontmatter.pdf'}]+[dict(a,pdf=a['article']+'/manuscript.pdf') for a in R['articles']]
toc_targets={l['page']+1 for l in D[1].get_links() if l['kind']==fitz.LINK_GOTO}
bookmarks={(r[1],r[2]) for r in D.get_toc()}
orig_expected=extra=pages=0
for a in roster:
 src=fitz.open(P/a['pdf']);off=a['page']-1;assert len(src)==a['pages']
 assert a['page'] in toc_targets and (a['title'],a['page']) in bookmarks,a
 for i,page in enumerate(src):
  before=page.get_text().strip()
  after=D[off+i].get_text()
  # The assembly adds this navigation caption to the first page of seven articles.
  if i==0 and a['article']!='intro':after=after.replace('Edition contents\n','',1)
  assert before==after.strip(),(a['article'],i)
  want=alinks(page,off);have=alinks(D[off+i])
  assert not want-have,(a['article'],i,list((want-have).items())[:3])
  additions=have-want
  assert all(kind=='goto' and 0<=target<len(D) for kind,target in additions),a
  orig_expected+=sum(want.values());extra+=sum(additions.values());pages+=1
for p in D:
 for kind,target in alinks(p):
  if kind=='goto':assert 0<=target<len(D)
idx=json.loads((P/'claim-index.json').read_text())['claims'];sup=fitz.open(P/'formalization-supplement.pdf')
base=args.edition_url.rstrip('/')
links={l['uri'] for p in sup for l in p.get_links() if l['kind']==fitz.LINK_URI}
want=set()
for c in idx:
 want.add(base+'/'+c['source']+'#L'+str(c['line']))
 if c.get('witness_url'):want.add(c['witness_url'])
 want.update(c.get('additional_witness_urls',[]))
assert want<=links,want-links
report=dict(edition_pages=len(D),standalone_pages=pages,preserved_original_annotations=orig_expected,extra_direct_annotations=extra,bookmarks=len(bookmarks),toc_destinations=len(toc_targets),supplement_pages=len(sup),supplement_required_unique_links=len(want),supplement_claims=len(idx),pdf_sha256=R['pdf_sha256'],supplement_sha256=sha('formalization-supplement.pdf'))
(P/'render-link-audit.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
