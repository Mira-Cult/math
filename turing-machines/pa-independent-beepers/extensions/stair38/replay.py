"""Shared overflow/restoration Stair cut engine. G=0, X=1, U=2, O=3, P=4."""
G,X,U,O,P=range(5)
R,L=1,-1
def author():
 T={}
 def q(s,r,w,d,v,m=False):
  assert (s,r) not in T
  T[s,r]=w,d,v,m
 def s(a,rr,d,v=None):
  for r in rr:q(a,r,r,d,v or a)
 q("FETCH",G,P,R,"SHELF")
 q("FETCH",X,O,L,"FX")
 q("FETCH",U,P,L,"FU")
 q("SHELF",U,O,R,"SHELF")
 q("SHELF",X,U,R,"STRIP")
 s("FETCH",[P],R)
 q("SHELF",G,U,L,"FETCH",True)
 q("FETCH",O,P,L,"FETCH")
 q("STRIP",X,G,R,"STRIP")
 s("STRIP",[U],R,"CAND")
 s("CAND",[G],R)
 q("CAND",X,G,L,"SEEK")
 s("CAND",[U],L,"LOW")
 s("SEEK",[G],L)
 s("SEEK",[U],L,"LOAN")
 s("LOAN",[X],L)
 q("LOAN",G,X,R,"RETURN")
 s("LOAN",[U],R,"RESTORE")
 s("RETURN",[X,G],R)
 s("RETURN",[U],R,"CAND")
 q("LOW",G,X,L,"LOW")
 s("LOW",[U],L,"FETCH")
 for a,r in (("FX",X),("FU",U)):
  s(a,[X,U],L)
  q(a,O,r,R,"RESTORE")
  s(a,[G],R,"RESTORE")
 q("FX",P,X,R,"RESTORE")
 q("FU",P,U,L,"FX")
 s("RESTORE",[X,U],R)
 q("RESTORE",G,X,R,"RETURN")
 q("RESTORE",O,X,L,"FETCH")
 q("RESTORE",P,U,L,"FETCH")
 return T

def enc(W,h=0):
 z=[g for j,b in enumerate(W) for g in ([U] if j else [])+[X]*b]
 return {h+1+i:g for i,g in enumerate(z[::-1]+[U,U])}
def abstract(W):
 if W is None:return (0,),2,-1
 z=0
 while z<len(W) and W[-z-1]==0:z+=1
 if z==len(W):
  size=z+2;out=[];a=1
  while size>0:
   b=min(a,size-1);out.append(b);a+=1;size-=b+1
  return tuple(out),2,-1
 y=list(W[:len(W)-z])
 c=y[-1]
 b=next((i for i in reversed(range(len(y)-1)) if y[i]<c),-1)
 y[-1]-=1;period=y[b+1:]
 size=z+2;j=0
 while size>0:
  a=min(size-1,period[j%len(period)])
  y.append(a);j+=1;size-=a+1
 return tuple(y),0,-1

def raw_cut(T,b,h=0):
 limit=100*(len(b)+3)**3
 b=b.copy();q="FETCH";marks=[];seen=set();high=0;overflow=False
 for t in range(limit):
  if t and q=="FETCH" and h not in b:return (t,h,b,marks,seen,high)
  r=b.get(h,G);a=q,r
  assert a in T,(t,h,a,b)
  seen.add(a)
  if a==("LOAN",U):
   assert not overflow
   high+=1;overflow=True
  if q=="RESTORE":
   assert r in ((X,U,G) if overflow else (X,U,O,P)),(t,h,a,overflow)
   if r==G:overflow=False
  w,d,q,m=T[a]
  if m:marks.append((t,h,a))
  if w:b[h]=w
  else:b.pop(h,None)
  h+=d
 raise RuntimeError(("limit",q,h,len(b)))

def test_cut(T,W,h=0):
 v,mc,delta=abstract(W)
 b=enc(W,h) if W is not None else {}
 n,k,out,marks,seen,high=raw_cut(T,b,h)
 assert (k,out,len(marks))==(h+delta,enc(v,h+delta),mc//2),(W,v,k,out,marks)
 return v,k,n,marks,seen,high


from pathlib import Path
from hashlib import sha256
import sys,re

OLD_TM="4a83bbd1deb4e2a7d264c001c9a55857c7e83ffbb8674df8aa6ce3ae0ad4d291"
OLD_EVENT="f5b434ff221108f78e0e9aa74722c7ad4ac04b83b1071ba6c79e275030101d73"

def parse_old(tm,marks):
 a=Path(tm).read_bytes();b=Path(marks).read_bytes()
 assert sha256(a).hexdigest()==OLD_TM and sha256(b).hexdigest()==OLD_EVENT
 assert b.decode().splitlines()==["state\tread\tlabel","11\t0\tbeep"]
 entry,*rows=a.decode().splitlines()
 assert entry=="entry=0" and len(rows)==26
 T={}
 for q,line in enumerate(rows):
  k,*slots=line.split()
  assert int(k)==q and len(slots)==2
  for read,arc in enumerate(slots):
   w,d,v=re.fullmatch(r"([01])([LR])(\d+)",arc).groups()
   T[q,read]=int(w),R if d=="R" else L,int(v)
 return T

def old_cut(T,b,h):
 b=b.copy();q=0;marks=[];prior=None
 for t in range(2000000):
  if t and q==0 and h not in b and prior==(5,0):return t,h,b,marks
  a=q,int(h in b)
  if a==(11,0):marks.append((t,h))
  w,d,q=T[a];prior=a
  if w:b.add(h)
  else:b.discard(h)
  h+=d
 raise RuntimeError("budget refused")

def bits(b):
 ans=set()
 for h,v in b.items():
  a,c={X:(1,0),U:(1,1)}[v]
  if a:ans.add(2*h)
  if c:ans.add(2*h+1)
 return ans

def cold(Old,T):
 W=None;h=j=0; b=set();ta=tb=0; clusters=[]
 for i in range(1000):
  v,k,t,m,S,H=test_cut(T,W,h)
  u,ell,b,p=old_cut(Old,b,j)
  assert (j-ell,k-h,b,len(p))==(0 if m else 2,-1,bits(enc(v,ell//2)),2*len(m)),(i,W)
  assert ell==2*(k+len(clusters)+bool(m))
  j=ell
  if p:clusters.append((i,[tb+tick for tick,_ in p],ta+m[0][0]))
  h=k;W=v;ta+=t;tb+=u
 assert (ta,tb,h,j,len(clusters))==(327830,710316,-1000,-1992,4)
 assert clusters==[(0,[11,15],1),(1,[55,59],14),(3,[187,191],63),(11,[1157,1161],448)]
 print("cold",ta,tb,h,j,clusters)

def words(W,n):
 if n==0:return
 for i in range((W[-1] if W else 0)+2):
  v=W+(i,);yield v
  yield from words(v,n-1)

def warm(T):
 N=ticks=0;arms=set()
 for W in words((),9):
  v,h,n,m,a,g=test_cut(T,W,13)
  if all(x==0 for x in W):assert m==[(len(W)+2,13+len(W)+2,("SHELF",G))]
  N+=1;ticks+=n;arms|=a
 assert (N,ticks,arms)==(23712,7227530,set(T))
 for W in [(0,1,2)+(3,)*64+(0,)*23,
           tuple(range(71))+tuple(range(69,2,-1))+(0,0)]:
  v,h,n,m,a,k=test_cut(T,W,13)
  assert k>=60 and not m
 print("warm",N,ticks,len(arms))

def mode_controls(T):
 for a,style,c,expect in [
  ("FU",O,0,{1:U}),
  ("FU",O,2,{-1:O,0:U,1:U}),
  ("FU",P,1,{0:U,1:U}),
  ("FU",P,2,{-1:X,0:U,1:U}),
  ("FX",P,2,{-1:P,0:X,1:X}),
 ]:
  b={-i:style for i in range(c)}|{1:P if a=="FU" else O}
  b={k:v for k,v in b.items() if v}
  q=a;h=0
  for _ in range(12):
   if q=="FETCH":break
   w,d,q,m=T[q,b.get(h,G)]
   assert not m
   if w:b[h]=w
   else:b.pop(h,None)
   h+=d
  assert (q,h,b)==("FETCH",0,expect)
 # Complete warm positive with both a plain O and the terminal P.
 b=enc((1,0));h=0;q="FETCH";seen=[];payout=[]
 for tick in range(1000):
  if tick and q=="FETCH" and h not in b:break
  a=q,b.get(h,G);seen.append((a,h))
  if a in (("FU",O),("FU",P)):payout.append((a,h))
  if a==("FU",P):assert h==0 and b.get(h-1,G)==G
  w,d,q,m=T[a]
  assert not m
  if w:b[h]=w
  else:b.pop(h,None)
  h+=d
 else:raise AssertionError("positive anchored control did not close")
 assert (q,h,b)==("FETCH",-1,enc((0,0,0,0),-1))
 assert payout==[(("FU",O),1),(("FU",P),0)]
 i=seen.index((("FU",P),0))
 assert seen[i+1]==(("FX",G),-1)
 v,h,t,m,_,_=test_cut(T,None)
 assert (v,h,t,m)==((0,),-1,11,[(1,1,("SHELF",G))])
 print("founder",v,h,t,m)

def emit(T):
 ids={"FETCH":0}
 for q,r in T:
  if q not in ids:ids[q]=len(ids)
 rows=[[None]*5 for _ in ids]
 for (q,r),(w,d,v,m) in T.items():
  rows[ids[q]][r]=f"{w}{'R' if d==1 else 'L'}{ids[v]}"
 print("state\tread\tlabel\n"+f"{ids['SHELF']}\t0\tbeep",file=sys.stderr)
 print("entry=0")
 for i,row in enumerate(rows):print(i,*(s or "---" for s in row))


def parse_literal(tm,events):
 data=Path(tm).read_bytes(); marks=Path(events).read_bytes()
 lines=data.decode("ascii").splitlines()
 assert lines[0]=="entry=0" and len(lines)==12
 assert marks==b"state\tread\tlabel\n1\t0\tbeep\n"
 T={}
 for p,line in enumerate(lines[1:]):
  q,*slots=line.split()
  assert q==str(p) and len(slots)==5, (p,line)
  for r,arm in enumerate(slots):
   if arm=="---":continue
   w,d,v=re.fullmatch(r"([0-4])([LR])(\d+)",arm).groups()
   assert int(v)<11, (p,r,arm)
   T[p,r]=(int(w),1 if d=="R" else -1,int(v))
 assert len(T)==38 and (1,0) in T
 return T,(1,0),data,marks

def literal_new_cut(T,event,b,h):
 q=0; marks=[]
 limit=100*(len(b)+3)**3
 for t in range(limit):
  a=q,b.get(h,0)
  if t and a==(0,0):return t,h,marks
  if a==event:marks.append((t,h))
  w,d,q=T[a]
  if w:b[h]=w
  else:b.pop(h,None)
  h+=d
 raise AssertionError(("new cut exceeded finite bound",q,h))

def cold_detached(T,event,Old):
 h=j=ta=tb=0
 W=None; a={}; b=set()
 cl=[]; clocks=[]
 for i in range(1000):
  prior=h
  v,mc,delta=abstract(W)
  t,h,m=literal_new_cut(T,event,a,h)
  assert (h,a,len(m))==(prior+delta,enc(v,h),mc//2),(i,W)
  if Old is not None:
   u,j,b,p=old_cut(Old,b,j)
   assert b==bits(enc(v,j//2)) and len(p)==2*len(m),(i,j,h)
   assert j==2*(h+len(cl)+bool(m)),(i,j,h)
   if p:cl.append((i,[tb+tick for tick,_ in p],ta+m[0][0]))
   tb+=u
  if m:clocks.append((i,ta+m[0][0],m[0][1]))
  W=v;ta+=t
 assert (ta,h)==(327830,-1000)
 assert [m[:2] for m in clocks]==[(0,1),(1,14),(3,63),(11,448)]
 print("cold new",ta,h,clocks)
 if Old is not None:
  assert (tb,j)==(710316,-1992)
  assert cl==[(0,[11,15],1),(1,[55,59],14),(3,[187,191],63),(11,[1157,1161],448)]
  print("cold reference",tb,j,cl)

def expected_bytes(T):
 from contextlib import redirect_stderr,redirect_stdout
 from io import StringIO
 ta,mb=StringIO(),StringIO()
 with redirect_stdout(ta),redirect_stderr(mb):emit(T)
 return ta.getvalue().encode("ascii"),mb.getvalue().encode("ascii")

def main():
 import argparse
 P=argparse.ArgumentParser(description=__doc__)
 P.add_argument("--emit",action="store_true",help="emit machine.tm to stdout and events.tsv to stderr")
 P.add_argument("--local-only",action="store_true",help="run the new machine without a Stair-26 reference")
 P.add_argument("--reference",nargs=2,type=Path,metavar=("MACHINE","EVENTS"),help="explicit Stair-26 files")
 P.add_argument("--literal",nargs=2,type=Path,metavar=("MACHINE","EVENTS"),help="override new literal files")
 a=P.parse_args()
 T=author()
 assert (len(T),len({q for q,r in T}),[k for k,v in T.items() if v[-1]])==(38,11,[("SHELF",0)])
 if a.emit:
  if a.local_only or a.reference or a.literal:P.error("--emit is a separate mode")
  emit(T);return
 if a.local_only and a.reference:P.error("choose either --local-only or --reference")
 here=Path(__file__).resolve().parent
 raw,event,x,y=parse_literal(*(a.literal or [here/"machine.tm",here/"events.tsv"]))
 assert (x,y)==expected_bytes(T), "literal files do not match the readable author"
 Old=None if a.local_only else parse_old(*(a.reference or [(here/".."/".."/"machines"/"M26")/"machine.tm",(here/".."/".."/"machines"/"M26")/"events.tsv"]))
 mode_controls(T)
 warm(T)
 cold_detached(raw,event,Old)

if __name__=="__main__":
 main()
