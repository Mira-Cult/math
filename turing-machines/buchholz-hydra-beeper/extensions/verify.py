#!/usr/bin/env python3
"""Standard-library replay of the published M60 and both delivered machines."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

BINARY_SHA="a0c1405e664c33a69c35523a131d37a024bf312fc7663b5d1b1898013ef4e45b"
TABLE_SHA="728e666ffb705d9b947210165fb93258652dfdfbd06ab31725d4c801cfa122b6"
NATIVES={
 "buchholz-77x4":(77,25,4,(21,0),"c81d699a44c15cdaffa196ed8030135a19226e34130ca4126ebaf689d64e16af"),
 "buchholz-76x6":(76,24,6,(15,0),"d0579a34d092222208d91bac7722a264e6d0d06c34547f64b5712a6f3401c150"),
}
G,N,O,U,A0,A1=range(6)
BOOT=("TailFirstTag",0)
BEFORE=("BeforeEOwner0",1)
RETURN=("ReturnFromNewTile0",1)
CLOSE_ISSUE=("ScopePairFirstV",1)
CLOSE_READ=("SeekScopeDebt",0)
QPROBES={
 (("Out1",0),("PreissuedPositive",0)),
 (("OutOneNextT",0),("Out1",0)),
 (("Src",0),("ComparePositiveBorrow",0)),
 (("Out1",0),("ComparePositiveRay",0)),
 (("Src",0),("CompareZeroBorrow",0)),
 (("Out0",0),("CompareZeroRay",0)),
 (("ProbeH1",0),("Out0",0)),
 (("PhysicalModeT",0),("ScopeNextTag",0)),
}

def checked(path,digest):
    raw=path.read_bytes()
    assert sha256(raw).hexdigest()==digest,path
    return raw.decode()

def public_source(table,binary):
    src=checked(table,TABLE_SHA)
    scope=src.split("def namedStep :",1)[1].split("/-- Cover blocks",1)[0]
    reads=scope.split("  | r, false =>",1)[1].split("  | r, true =>",1)
    named={}
    for b,side in enumerate(reads):
        entries=re.findall(r"^\s*\| \.(\w+) => some \((true|false), \.([LR]), \.(\w+)\)\s*$",side,re.M)
        for r,w,d,z in entries:
            assert (r,b) not in named
            named[r,b]=int(w=="true"),1 if d=="R" else -1,z
    assert len(named)==143 and len({r for r,b in named})==94
    scope=src.split("def coverBlocksList :",1)[1].split("/-- Cover blocks from",1)[0]
    cover=[set(re.findall(r"\.(\w+)",line))for line in re.findall(r"\[([^\[\]]*)\]",scope)]
    assert len(cover)==60 and all(cover)
    L=checked(binary,BINARY_SHA).splitlines()
    assert L[:3]==["entry q0","mark q3 0",""]
    stock={}
    for q,line in enumerate(L[3:]):
        n,*opts=line.split()
        assert n==f"q{q}" and len(opts)==2
        for b,arm in enumerate(opts):
            w,d,z=re.fullmatch(r"([01])([LR])q(\d+)",arm).groups()
            stock[q,b]=int(w),1 if d=="R" else -1,int(z)
    assert len(stock)==120
    transfers=0
    for q,C in enumerate(cover):
        for r in C:
            for b in (0,1):
                if (r,b) not in named:continue
                w,d,p=named[r,b]
                x,y,qnext=stock[q,b]
                assert (w,d)==(x,y) and p in cover[qnext]
                assert ((r,b)==("RenewTestT",0))==((q,b)==(3,0))
                transfers+=1
    assert transfers==144
    return named,cover,stock

def native(root,name):
    arms,count,ink,mark,digest=NATIVES[name]
    e,*rows=checked(root/(name+".tm"),digest).splitlines()
    assert e=="entry=0" and len(rows)==count
    T={}
    for q,line in enumerate(rows):
        n,*cells=line.split()
        assert int(n)==q and len(cells)==ink
        for g,cell in enumerate(cells):
            if cell=="---":continue
            w,d,z=re.fullmatch(r"([0-5])([LR])(\d+)",cell).groups()
            assert int(w)<ink and int(z)<count
            T[q,g]=int(w),1 if d=="R" else -1,int(z)
    assert len(T)==arms
    events=(root/(name+".events.tsv")).read_text().splitlines()
    assert len(events)==2 and events[0]=="state\tread\tlabel"
    q,g,kind=events[1].split("\t")
    assert kind=="beep" and (int(q),int(g))==mark
    C=json.loads((root/(name+"-roles.json")).read_text())
    assert C["alphabet"]==ink
    R=[tuple(r)for r in C["rows"]];F=C["image"]
    assert R[0]==BOOT and len(set(R))==len(F)==len(R) and F[0]==0 and set(F)==set(range(count))
    ids={r:i for i,r in enumerate(R)};roles={};covered=set()
    for r,g,w,d,z,span,event in C["lease_arms"]:
        r,z=tuple(r),tuple(z);k=(r,g)
        assert k not in roles and 0<=g<ink and 0<=w<ink and d in (-1,1)
        assert 1<=span<=5 and len(event)<=1 and all(0<=j<span for j in event)
        p=(F[ids[r]],g)
        assert T[p]==(w,d,F[ids[z]]) and (p==mark)==bool(event)
        covered.add(p);roles[k]=w,d,z,span,tuple(event)
    assert covered==T.keys() and len(roles)==(85 if ink==4 else 83)
    return T,mark,roles,{r:F[i]for i,r in enumerate(R)}

def replay(named,cover,stock,X,Y):
    K0,pin0,src0,map0=X;K1,pin1,src1,map1=Y
    r0=r1=r=BOOT
    q0=map0[BOOT];q1=map1[BOOT];s=0
    a={};b={};h=hs=t=0;bits=set();mark=[];owner_blank=set()
    seen0=set();seen1=set();paid0=set();paid1=set();counts=Counter()
    def projection(tape,i):
        x=tape.get(i,0)
        if i in owner_blank:
            assert x==G
            return O
        return {A0:G,A1:O}.get(x,x)
    def relates(a,b):
        return a==b or (a,b) in QPROBES
    for tick in range(309505):
        assert hs//2==h and relates(r,r0) and r1==(RETURN if r0==BEFORE else r0)
        assert r[0] in cover[s] and r[1]==hs%2
        x=a.get(h,0);y=b.get(h,0)
        v=int(2*h in bits)+2*int(2*h+1 in bits)
        assert projection(a,h)==projection(b,h)==v
        w,d,p,n,m=src0[r0,x];w1,d1,p1,n1,m1=src1[r1,y]
        assert (d1,n1,m1)==(d,n,m) and p1==(RETURN if p==BEFORE else p)
        assert q0==map0[r0] and q1==map1[r1]
        assert K0[q0,x]==(w,d,map0[p]) and K1[q1,y]==(w1,d,map1[p1])
        assert ((q0,x)==pin0)==((q1,y)==pin1)==bool(m)
        seen0.add((r0,x));seen1.add((r1,y));paid0.add((q0,x));paid1.add((q1,y))
        if (r0,x)==(CLOSE_ISSUE,U):
            assert w==w1==G and h not in owner_blank
            owner_blank.add(h);counts["closing issued"]+=1
        elif (r0,x)==(CLOSE_READ,G):
            if h in owner_blank:
                assert projection(a,h+1)==N
                owner_blank.remove(h);counts["closing reclaimed"]+=1
            else:
                assert projection(a,h+1)==G
                counts["virgin frontier"]+=1
        if r0==CLOSE_READ and x==O:
            assert projection(a,h+1)==G
            counts["ordinary H return"]+=1
        touched={h}
        for j in range(n):
            g=int(hs in bits)
            assert r[0] in cover[s] and r[1]==hs%2
            z,v,zr=named[r[0],g]
            b0,d0,s1=stock[s,g]
            assert (z,v)==(b0,d0) and zr in cover[s1]
            assert ((s,g)==(3,0))==((r[0],g)==("RenewTestT",0))==(j in m)
            if j in m:mark.append([t+j,tick])
            touched.add(hs//2)
            if z:bits.add(hs)
            else:bits.discard(hs)
            hs+=v;s=s1;r=zr,hs%2
        if w:a[h]=w
        else:a.pop(h,None)
        if w1:b[h]=w1
        else:b.pop(h,None)
        for i in touched:
            value=int(2*i in bits)+2*int(2*i+1 in bits)
            assert projection(a,i)==projection(b,i)==value
        h+=d;t+=n;r0=p;r1=p1;q0=map0[p];q1=map1[p1]
    assert (t,hs,h,len(bits),mark)==(638667,4619,2309,2836,[[2,1],[306,130]])
    for tape in a,b:
        exact={2*i+k for i in tape.keys()|owner_blank
               for k in (0,1) if (projection(tape,i)>>k)&1}
        assert exact==bits
    assert len(seen0)==85 and len(seen1)==83 and len(paid0)==77 and len(paid1)==76
    assert not owner_blank
    assert counts=={"closing issued":166,"closing reclaimed":166,"virgin frontier":35,"ordinary H return":248}
    assert {i:x for i,x in b.items()if x in (A0,A1)}=={2301:A1}
    return {"M60_moves":t,"native_moves_each":309505,"heads":[hs,h,h],"decoded_ones":len(bits),
            "marks_M60_and_both_native":mark,"authored_covered":[85,83],"paid_covered":[77,76],
            "typed_counts":counts,"remaining_six_ink_loan":[2301,A1]}

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("table",type=Path,help="pinned public Machine59/Table.lean")
    p.add_argument("m60",type=Path,help="pinned public paired-context60.tm")
    p.add_argument("--release",type=Path,default=Path(__file__).resolve().parent)
    a=p.parse_args()
    print(json.dumps(replay(*public_source(a.table,a.m60),
         *[native(a.release,n)for n in NATIVES]),sort_keys=True,separators=(",",":")))
if __name__=="__main__":
    if not __debug__:raise SystemExit("run without Python optimization (-O)")
    main()
