"""Independent finite checker for the finalized binary table (Python 3)."""
from hashlib import sha256
from pathlib import Path
from random import Random

EXPECTED = "4a83bbd1deb4e2a7d264c001c9a55857c7e83ffbb8674df8aa6ce3ae0ad4d291"
RAW = (38,1,10,12,13,14,15,16,17,18,22,26,27,28,30,33,35,36,37,0,39,46,48,49,78,79)
Q = {q:i for i,q in enumerate(RAW)}
MARK = Q[26], 0
SETTLE, READY = (Q[14],0),(Q[38],0)

def load():
    data=Path(__file__).with_name('machine.tm').read_bytes()
    assert sha256(data).hexdigest()==EXPECTED
    header,*lines=data.decode('ascii').splitlines()
    assert header=='entry=0' and len(lines)==26
    machine=[]
    for i,line in enumerate(lines):
        label,*arms=line.split()
        assert int(label)==i and len(arms)==2
        cooked=[]
        for arm in arms:
            w,d,k=int(arm[0]),arm[1],int(arm[2:])
            assert w in (0,1) and d in 'LR' and 0<=k<26
            cooked.append((w,1 if d=='R' else -1,k))
        machine.append(cooked)
    return machine

def tape(W,h):
    glyph='U'.join('X'*a for a in W)[::-1]+'UU'
    P=set()
    for i,g in enumerate(glyph):
        x=h+2+2*i
        P.add(x)
        if g=='U':
            P.add(x+1)
    return P

def word(glyph):
    out=[0]
    for b in glyph:
        if b=='X':
            out[-1]+=1
        else:
            out.append(0)
    return tuple(out)

def stair(r):
    a='';j=1
    while len(a)<r:
        a+='U'+'X'*j
        j+=1
    return word(a[1:r])

def expected(W,h,blank):
    if not any(W):
        r=1 if blank else len(W)+2
        g=h+2*r+1
        return stair(r),h,((2*r+9,g),(2*r+13,g+2)),0
    i=len(W)-1
    while W[i]==0:
        i-=1
    c,z=W[i],len(W)-1-i
    j=i-1
    while j>=0 and W[j]>=c:
        j-=1
    assert (W[j] if j>=0 else 0)==c-1
    pre=W[:i]+(c-1,)
    p=''.join('X'*a+'U' for a in pre[j+1:])
    add=(p*((z+1+len(p)-1)//len(p)))[:z+1]
    return pre+word(add),h-2,(),i-1-j

def cut(M,W,h,B=None,blank=False,cap=2_000_000):
    if B is None:
        B=set() if blank else tape(W,h)
    assert B==(set() if blank else tape(W,h))
    q,x,prev=Q[38],h,None
    E=[];A=set();hi=0
    for t in range(cap):
        b=int(x in B);a=q,b
        if a==READY and prev==SETTLE:
            break
        if a==MARK:
            r=1 if blank else len(W)+2
            assert not any(W)
            base={h+1+2*j for j in range(r)}
            assert B==(base if not E else base|{h+2*r+2})
            E.append((t,x))
        if a==(Q[33],1) and prev in {(Q[35],1),(Q[1],1)}:
            hi+=1
        if a==(Q[48],0):
            assert not any(W)
        A.add(a)
        w,d,q=M[q][b]
        (B.add if w else B.discard)(x)
        x+=d;prev=a
    else:
        raise AssertionError(('cut limit',W,t,q,x))
    V,y,marks,H=expected(W,h,blank)
    assert (x,E,hi)==(y,list(marks),H),(W,(x,E,hi),(y,marks,H))
    assert B==tape(V,x),(W,V,x,sorted(B^tape(V,x))[:30])
    return V,x,B,t,E,hi,A

def main():
    assert Path(__file__).with_name("events.tsv").read_text() == "state\tread\tlabel\n11\t0\tbeep\n"
    M=load();R=Random(160823)
    W,h,B,total,E0,high,seen=cut(M,(),0,blank=True)
    print("LITERAL",EXPECTED,"ROWS",len(M),"ENTRY",Q[38],"MARK",MARK)
    print("COLD",total,h,W,E0)
    rows=[(total,h,W)]
    for i in range(400):
        W,h,B,t,E,H,A=cut(M,W,h,B)
        E0.extend((total+j,x)for j,x in E)
        total+=t;high+=H;seen|=A
        if i<6:rows.append((total,h,W))
    print("COLD 400 MORE",total,"strict rejects",high,"marks",len(E0),E0[:12],"arms",len(seen))
    print("FIRST CUTS",rows)
    high=total=0
    warm=[(1,2,3,4,4,2,0,0),(1,2,3,4,5,6,7,7,3)+12*(0,),
          (1,0),(1,2),(1,2,2,1,0,0),(1,2,3,3,3,0)]
    for j in range(900):
        if j<150:
            W=(0,)*R.randrange(1,120)
        else:
            W=[];c=0
            for _ in range(R.randrange(2,37)):
                c=R.randrange(c+2);W.append(c)
            W=tuple(W)+(0,)*R.randrange(12)
        warm.append(W)
    for W in warm:
        V,h,B,t,E,H,A=cut(M,W,R.randrange(-100,101))
        total+=t;high+=H;seen|=A
    print("WARM",len(warm),total,"strict rejects",high,"ALL ARMS",len(seen))
    assert seen=={(q,b)for q in range(26)for b in (0,1)}

if __name__=='__main__':
    main()
