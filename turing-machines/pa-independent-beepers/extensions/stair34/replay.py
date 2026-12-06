"""Independent replay of the published literal Stair-34 chart."""
from hashlib import sha256
from itertools import combinations_with_replacement
from pathlib import Path
import re

HERE=Path(__file__).resolve().parent
PIN="e271d19f765bc23061e98b2473a35aea39276feceeae8018984d1a416f47b22a"
D={"N":(0,1),"S":(0,-1),"E":(1,0),"W":(-1,0)}

def parse(deck,marks):
    assert sha256(deck.encode()).hexdigest()==PIN
    assert marks=="state\tread\tlabel\n1\t0\tbeep\n"
    header,*rows=deck.splitlines()
    assert header=="entry=0" and len(rows)==11
    t={}
    for q,row in enumerate(rows):
        i,*slots=row.split()
        assert int(i)==q and len(slots)==7
        for r,a in enumerate(slots):
            if a!="---":
                w,d,z=re.fullmatch(r"([0-6])([EWNS])(\d+)",a).groups()
                assert int(z)<11
                t[q,r]=int(w),*D[d],int(z),(q,r)==(1,0)
    assert len(t)==34
    return t

def law(v):
    if not v or not any(v):
        k=len(v or ())+1
        return (k,)+(0,)*(k+1),1,k
    p=max(i for i,c in enumerate(v) if c)
    c=v[p];b=p
    while b and v[b-1]>=c:b-=1
    u=v[:p]+(c-1,);d=u[b:]
    tail=tuple(d[j%len(d)] for j in range(len(v)-p))
    return u+tail,0,sum(tail)

def paint(v,l,y):
    return {(l+i,y+j):(1 if j else 2) for i,h in enumerate(v) for j in range(h+1)}

def slab(b,y):
    return {p:(2 if p[1]==y and v in (4,5) else v) for p,v in b.items() if p[1]>=y}

def macro(t,b,p,seen,log=None):
    b=b.copy();q=0;ev=[];push=0;root=0;y=p[1]
    for tick in range(2_000_000):
        a=q,b.get(p,0)
        if tick and a==(0,0):return tick,p,b,ev,push,root
        if log is not None:log.append((tick,p,a))
        seen.add(a)
        w,dx,dy,q,m=t[a]
        if w:b[p]=w
        else:b.pop(p,None)
        if m:ev.append(tick)
        push+=a==(9,4);root+=a==(9,3)
        p=p[0]+dx,p[1]+dy
        assert p[1]>=y
    raise AssertionError("cut limit")

def words(v=(),d=9):
    if d:
        for h in range((v[-1] if v else 0)+2):
            u=v+(h,);yield u;yield from words(u,d-1)

def audit(deck, marked):
    t=parse(deck, marked)
    b={};p=(0,0);l=n=0;v=None;ev=[];seen=set()
    first=[]
    for j in range(1001):
        u,m,c=law(v)
        z,p,b,e,po,pr=macro(t,b,p,seen)
        l-=m;n+=z;ev.extend(n-z+i for i in e)
        if j<4:first.append((n,p,u,tuple(n-z+i for i in e)))
        assert p==(l+len(u),0) and len(e)==m
        assert (po,pr)==((0,c) if m else (c,0))
        assert slab(b,0)==paint(u,l,0)
        assert [p for p,a in b.items() if a==5]==([(l,0)] if m else [])
        v=u
    assert (n,p,ev,seen)==(1658611,(1003,0),[1,50],set(t))
    assert first==[(8,(2,0),(1,0,0),(1,)),(37,(3,0),(0,0,0,0),()),
        (117,(5,0),(5,0,0,0,0,0,0),(50,)),(578,(6,0),(4,)*8,())]
    print("34/11/7 cold 1001",n,p,ev,"all 34 paid arms; actual bare height 5 root",first[2])

    cases=0
    for i,v in enumerate(words()):
        l,y=-3,6; b=paint(v,l,y)
        if i%2:
            for j in range(0,len(v),3):b[l+j,y]=4
        dead={(j,y-1):1+((i+j)%6) for j in range(-12,30)}
        u,m,c=law(v);z,p,b,e,po,pr=macro(t,b|dead,(l+len(v),y),set())
        assert p==(l-m+len(u),y) and len(e)==m
        assert (po,pr)==((0,c) if m else (c,0))
        assert slab(b,y)==paint(u,l-m,y) and all(b[p]==a for p,a in dead.items())
        assert [p for p,a in b.items() if a==5 and p[1]>=y]==([(l-1,y)] if m else [])
        cases+=1
    assert cases==23712
    l,y=10,7;v=(0,)*6; record=[]
    _,p,b,e,po,pr=macro(t,paint(v,l,y),(l+len(v),y),set(),record)
    assert (len(e),po,pr)==(1,0,7)
    assert [p for _,p,a in record if a==(10,0)]==[(l-1,y+j) for j in range(1,8)]
    assert [p for _,p,a in record if a==(9,3)]==[(l+j,y) for j in range(7)]
    assert len([1 for _,_,a in record if a==(9,0)])==1
    print("warm",cases,"paid width-six seven ordered coupons on one root")

    # Three true blank-run refusals from deleting distinct authority arms.
    for arm,tick,spot in [((9,0),7,(1,0)),((1,5),15,(-1,0)),((10,6),159,(-2,1))]:
        bad=t.copy();del bad[arm]
        b={};p=(0,0);q=0
        for i in range(tick+1):
            a=q,b.get(p,0)
            if a not in bad:
                assert (i,p,a)==(tick,spot,arm)
                break
            w,x,y,q,m=bad[a]
            if w:b[p]=w
            else:b.pop(p,None)
            p=p[0]+x,p[1]+y
        else:raise AssertionError("missing real check not observed")
    print("actual fresh boundary, retained-root repay, and old ordinary tooth refuse",7,15,159)

    # Exact static compatibility is not a lower bound on changed traces.
    fits=set(combinations_with_replacement(range(11),2))
    reads={q:{r for k,r in t if k==q} for q in range(11)}
    while True:
        bad=set()
        for p,q in fits:
            for r in reads[p]&reads[q]:
                w,x,y,z,m=t[p,r];W,X,Y,Z,M=t[q,r]
                if (w,x,y,m)!=(W,X,Y,M) or tuple(sorted((z,Z))) not in fits:
                    bad.add((p,q));break
        if not bad:break
        fits-=bad
    assert len(fits)==15 and not any(p!=q and reads[p]&reads[q] for p,q in fits)
    print("no exact static overlapping merge in the native support")

if __name__=="__main__":
    audit((HERE/"table.txt").read_text(encoding="ascii"),
          (HERE/"marked.tsv").read_text(encoding="ascii"))
