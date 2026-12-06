"""Shared-bootstrap singleton Stair: 36-arm author and detached checker."""
from argparse import ArgumentParser
from itertools import product
from hashlib import sha256
from pathlib import Path
import sys

G,X,U,O,P=range(5)
R,L=1,-1

def author():
    T={}
    def arm(q,r,w,d,v,m=False):
        assert (q,r) not in T
        T[q,r]=(w,d,v,m)
    def sweep(q,reads,d,v=None):
        for r in reads: arm(q,r,r,d,v or q)
    arm("FETCH",G,P,R,"SHELF")
    arm("FETCH",X,O,L,"FX")
    arm("FETCH",U,P,L,"FU")
    arm("FETCH",P,X,L,"FETCH")
    arm("SHELF",U,P,R,"SHELF")
    arm("SHELF",X,U,R,"STRIP")
    arm("SHELF",G,U,L,"RESTORE",True)
    arm("STRIP",X,G,R,"STRIP")
    sweep("STRIP",[U],R,"CAND")
    sweep("CAND",[G],R)
    arm("CAND",X,G,L,"SEEK")
    sweep("CAND",[U],L,"LOW")
    sweep("SEEK",[G],L)
    sweep("SEEK",[U],L,"LOAN")
    sweep("LOAN",[X],L)
    arm("LOAN",G,X,R,"RETURN")
    sweep("LOAN",[U],R,"RESTORE")
    sweep("RETURN",[X,G],R)
    sweep("RETURN",[U],R,"CAND")
    sweep("RETURN",[P],L,"LOAN")
    arm("LOW",G,X,L,"LOW")
    arm("LOW",U,P,L,"LOAN")
    for q,r in (("FX",X),("FU",U)):
        sweep(q,[X,U],L)
        arm(q,P,r,R,"RESTORE")
        sweep(q,[G],R,"RESTORE")
    sweep("RESTORE",[X,U],R)
    arm("RESTORE",G,X,R,"RETURN")
    arm("RESTORE",O,X,L,"FETCH")
    arm("RESTORE",P,U,L,"FETCH")
    return T

def encoding(W,h):
    a=[]
    if W is None: return {}
    for j,d in enumerate(W):
        if j: a.append(U)
        a.extend([X]*d)
    a=a[::-1]+[U,U]
    return {h+1+i:r for i,r in enumerate(a)}

def formula(W):
    if W is None: return (0,),True,0,0
    z=0
    while z<len(W) and W[-1-z]==0:z+=1
    if z==len(W):return (z+1,),True,0,0
    Y=W[:len(W)-z]
    c=Y[-1]
    i=next((i for i in range(len(Y)-2,-1,-1) if Y[i]<c),-1)
    b=Y[i] if i>=0 else 0
    base=Y[:-1]+(c-1,)
    period=base[i+1:]
    N=z+2
    extra=[]
    while N:
        d=min(period[len(extra)%len(period)],N-1)
        extra.append(d)
        N-=d+1
    return base+tuple(extra),False,c-1-b,len(Y)-2-i

def cut(T,b,h):
    q="FETCH"
    marks=[];scope=set(); history=[]; phase=None; i=0; highs=loans=0
    lim=100*(len(b)+3)**3
    while i<lim:
        r=b.get(h,G)
        a=q,r
        if i and a==("FETCH",G):
            assert phase is None
            return i,h,marks,scope,(loans,highs),history
        w,d,q,m=T[a]
        if m:marks.append((i,h))
        if a==("LOW",U):
            assert phase is None
            phase="low",h
            history.append((i,h,"low"))
        if a==("LOAN",U) and phase is None:
            phase="high",None
            highs+=1
        if a==("RETURN",P):
            assert phase==("low",h)
            loans+=1
            history.append((i,h,"retry"))
        if a[0]=="RESTORE":
            if phase is None:
                assert r in (X,U,O,P)
            elif phase[0]=="high":
                assert r in (X,U,G)
                if r==G:phase=None
            else:
                assert r in (X,P)
                if r==P:
                    assert phase==("low",h)
                    phase=None
                    history.append((i,h,"return"))
        if a==("FETCH",P): assert m is False and len(marks)==1
        scope.add(a)
        if w:b[h]=w
        else:b.pop(h,None)
        h+=d
        i+=1
    raise AssertionError(("cut refuses",q,h))

def check_word(T,W,h=0):
    v,m,k,r=formula(W)
    b=encoding(W,h)
    t,h1,m1,a,counts,hist=cut(T,b,h)
    assert (h1,b,len(m1),counts)==(h-1,encoding(v,h-1),m,(k,r)), (W,h1,b,v,m1,counts,k,r,hist)
    if m:
        assert m1==[(1,1+h)] if W is None else m1==[(len(W)+2,h+len(W)+2)]
    if W is not None:
        assert sum(v)+len(v)==sum(W)+len(W)+(2 if m else 1)
    return t,a,hist

def components(W):
    S=[[]]
    for x in W:
        if x==0:S.append([])
        else:S[-1].append(x-1)
    return [tuple(x) for x in S]

def rank(W):
    ans=[]
    for x in components(W)[0 if W and W[0] else 1:]:
        a=rank(x)
        while ans and ans[-1]<a:ans.pop()
        ans.append(a)
    return tuple(ans)

def nf(W):
    if not any(W):return True
    C=components(W)
    if not C[0]:return False
    while C and not C[-1]:C.pop()
    return all(C) and all(nf(x) for x in C) and all(rank(a)>=rank(b) for a,b in zip(C,C[1:]))

def catalog(cap):
    for i in range(cap):
        yield (i,)
        for W in catalog(cap-i-1):
            yield (i,)+W

def check_greedy():
    u=list(catalog(9))
    signed=[(W,sum(W)+len(W),rank(W)) for W in u]
    n=0
    for W,s,a in signed:
        if s==9 or not any(W) or not nf(W):continue
        Y=W
        while not Y[-1]:Y=Y[:-1]
        v,m,*_=formula(W)
        z=rank(Y)
        assert not m and nf(v) and rank(v)==max(b for _,r,b in signed if r<=s+1 and b<z), (W,v,z)
        n+=1
    return n

def cold(T,n):
    W=None;b={};h=t0=0;marks=[];starts=[];sc=set()
    for i in range(n):
        predicted,m,k,r=formula(W)
        t,h,ms,a,counts,his=cut(T,b,h)
        assert h==-i-1 and b==encoding(predicted,h) and len(ms)==m and counts==(k,r)
        assert nf(predicted)
        sc|=a
        if m: marks.extend((i,t0+dt,x,predicted) for dt,x in ms)
        if i<10:starts.append((i,predicted,t))
        W=predicted;t0+=t
    print("cold",n,t0,h,len(sc),marks)
    print("first cuts",starts)
    return marks

def ids(T):
    S={"FETCH":0}
    for q,r in T:
        if q not in S:S[q]=len(S)
    return S

def literal(T):
    S=ids(T)
    rows=[["---"]*5 for q in S]
    for (q,r),(w,d,v,m) in T.items():
        rows[S[q]][r]=f"{w}{'R' if d==1 else 'L'}{S[v]}"
    return "entry=0\n"+"".join(f"{i} "+" ".join(row)+"\n" for i,row in enumerate(rows)), "state\tread\tlabel\n1\t0\tbeep\n"

def parse(path1,path2):
    data=Path(path1).read_text("ascii")
    event=Path(path2).read_text("ascii")
    head,*lines=data.splitlines()
    assert head=="entry=0" and len(lines)==11 and event=="state\tread\tlabel\n1\t0\tbeep\n"
    A={}
    for j,line in enumerate(lines):
        n,*slots=line.split(); assert str(j)==n and len(slots)==5
        for a,v in enumerate(slots):
            if v=="---":continue
            assert v[1] in "LR" and 0<=int(v[0])<5 and 0<=int(v[2:])<11
            A[j,a]=(int(v[0]),1 if v[1]=="R" else -1,int(v[2:]))
    assert len(A)==36
    return A

def detached(tape,event,marks,n):
    A=parse(tape,event); m=[]; W=None; b={};h=0;q=0;t=0;i=0;sc=set()
    while i<n:
        k=q,b.get(h,0)
        if t and k==(0,0):
            W,*_=formula(W)
            assert b==encoding(W,-i-1) and h==-i-1,(i,W,t,h)
            i+=1
            if i==n:break
        if k==(1,0):m.append((i,t,h))
        w,d,q=A[k];sc.add(k)
        if w:b[h]=w
        else:b.pop(h,None)
        h+=d;t+=1
    assert m==[p[:3] for p in marks]
    print("detached",n,t,h,len(sc))


OLD_MACHINE="d53f5196f656425f1ac0bbeee804aee28dc7e778988df0a9ccf2ab76fd622082"
OLD_EVENT="9014145ef8e85d790737876826066337adec72e74f3c4fcad0b3348dc637962a"
OLD_ROWS="FETCH SHELF BOOT_U STRIP CAND SEEK LOAN RETURN LOW FX FU RESTORE".split()

def load_old(path,event):
    a=Path(path).read_bytes(); b=Path(event).read_bytes()
    assert sha256(a).hexdigest()==OLD_MACHINE and sha256(b).hexdigest()==OLD_EVENT
    head,*lines=a.decode("ascii").splitlines()
    assert head=="entry=0" and len(lines)==12
    A={}
    for i,line in enumerate(lines):
        k,*slots=line.split()
        assert k==str(i) and len(slots)==5
        for r,v in enumerate(slots):
            if v!="---":
                A[OLD_ROWS[i],r]=(int(v[0]),1 if v[1]=="R" else -1,OLD_ROWS[int(v[2:])])
    assert len(A)==37
    return A

def matched(T,A,n,old_shape=None):
    h=0; t=0; i=0; touched=set(); bank=set()
    owner=old_shape
    Lft=encoding(old_shape,h); Rgt=Lft.copy()
    p=q="FETCH"
    stats={"new_boot":0,"new_paint":0,"payout":0,"low_retry":0}
    while i<n:
        x=Lft.get(h,G); y=Rgt.get(h,G)
        assert q==("RESTORE" if p=="BOOT_U" else p)
        assert y==(P if h in bank else x),(i,t,h,p,q,x,y,bank)
        if t and p=="FETCH" and x==G:
            new_shape,*_=formula(owner)
            assert not bank and Lft==Rgt==encoding(new_shape,-i-1) and h==-i-1
            touched.add((i,t,h))
            owner=new_shape
            i+=1
            if i==n:break
        a=p,x; r=q,y
        w,d,p2=A[a]; v,e,q2,m=T[r]
        assert d==e and m==(a==("SHELF",G)), (i,t,h,a,r)
        if a in (("FETCH",G),("SHELF",U)):
            assert h not in bank and w==O and v==P
            bank.add(h)
        if a in (("BOOT_U",O),("FETCH",O),("FX",O),("FU",O)):
            assert h in bank and w==v
            bank.remove(h)
            if a[0]=="BOOT_U":
                assert r==("RESTORE",P) and w==U
                stats["new_boot"]+=1
            elif a[0]=="FETCH":
                assert r==("FETCH",P) and w==X
                stats["new_paint"]+=1
            else:
                stats["payout"]+=1
        if r==("RETURN",P):
            assert h not in bank; stats["low_retry"]+=1
        assert v==(P if h in bank else w),(i,t,h,a,r,w,v)
        if w:Lft[h]=w
        else:Lft.pop(h,None)
        if v:Rgt[h]=v
        else:Rgt.pop(h,None)
        p,q=p2,q2; h+=d; t+=1
    assert len(touched)==n
    return t,stats

def match_tests(T,files):
    A=load_old(*files)
    t,s=matched(T,A,1000)
    assert t==800298 and s["new_boot"]==3
    print("matched 37/36 cold",t,s)
    for W in [(100,), (7,2,15,8,21,20,0,0), (0,)*256,
              (3,1,3,0,3), (0,1,0,1,0)]:
        t,s=matched(T,A,1,W)
        print("matched warm",W if len(W)<20 else ("zeros",len(W)),t,s)


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("--emit",action="store_true",help="emit machine.tm to stdout and events.tsv to stderr")
    p.add_argument("--literal",nargs=2,metavar=("MACHINE","EVENTS"),help="override the shipped literal files")
    p.add_argument("--match37",nargs=2,metavar=("OLD_MACHINE","OLD_EVENTS"),help="optional: compare separately supplied pinned predecessor files")
    p.add_argument("--cuts",type=int,default=1000)
    o=p.parse_args()
    T=author()
    assert len(T)==36 and len(ids(T))==11
    assert [key for key,arm in T.items() if arm[-1]]==[("SHELF",G)] and ids(T)["SHELF"]==1
    if o.emit:
        a,b=literal(T);sys.stdout.write(a);sys.stderr.write(b);return
    here=Path(__file__).resolve().parent
    paths=o.literal or (here/"machine.tm",here/"events.tsv")
    assert tuple(Path(path).read_bytes() for path in paths)==tuple(x.encode("ascii") for x in literal(T)), "literal files do not match the readable author"
    n=ticks=0; seen=set()
    for d in range(1,8):
        for W in product(range(4),repeat=d):
            t,a,_=check_word(T,W,13)
            n+=1;ticks+=t;seen|=a
    assert n==21844 and seen==set(T)
    for W in [(100,), (7,2,15,8,21,20,0,0),
              (1,9,17,3,16,25,32,11,14,3,0,0), (0,)*256]:
        t,a,hist=check_word(T,W,13)
        print("control",W if len(W)<20 else ("zeros",len(W)),t,len([x for x in hist if x[2]=="retry"]))
    print("warm",n,ticks,len(seen),"greedy",check_greedy())
    m=cold(T,o.cuts)
    detached(*paths,m,o.cuts)
    if o.match37:match_tests(T,o.match37)

if __name__=="__main__":
    main()
