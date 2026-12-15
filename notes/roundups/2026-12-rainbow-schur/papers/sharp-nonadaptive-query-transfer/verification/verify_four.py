"""Solver-free primal/dual check for depth-four binary address."""
from itertools import combinations

I,N=7,15
LEAF=(1<<N)-(1<<I)
RULES=(
 ((0,1,3,7),6,(-6,6,6,-6,6,-6,-6,-6,6,-6,-6,6,-6,6,-2,-2)),
 ((0,1,7,9),3,(-3,3,-3,3,3,-3,-3,3,-3,3,3,-3,3,-3,3,-3)),
 ((0,3,7,8),4,(-4,-4,-4,4,4,-4,-4,-4,-4,4,4,-4,4,-4,4,-4)),
 ((1,3,7,8),8,(-8,8,-8,8,8,-8,-8,-8,-8,-8,8,-8,8,8,8,0)),
)
WORDS=((128,78),(896,22),(898,2),(1920,15),(2179,8),(2436,16),
       (2734,11),(2963,4),(7056,2),(7059,18),(8065,8),(10926,2),
       (11173,5),(11191,2),(12197,22),(16256,6),(16261,64),(32640,23))

def move(e):
    p=[0]*N
    flip=0
    for j in range(I):
        b=(e>>j)&1
        flip^=b<<p[j]
        p[2*j+1],p[2*j+2]=2*p[j]+1+b,2*p[j]+2-b
    assert sorted(p)==list(range(N))
    return p,flip

def sign(x):
    j=0
    while j<I:
        j=2*j+1+((x>>j)&1)
    return 2*((x>>j)&1)-1

def bits(x,S):
    return sum(((x>>j)&1)<<i for i,j in enumerate(S))

def main():
    G=[move(e) for e in range(1<<I)]
    assert sum(w for _,w,_ in RULES)==21
    fs=[]
    for S,w,b in RULES:
        l=sum((j>=I)<<i for i,j in enumerate(S))
        assert max(map(abs,b))<=w and all((b[u]-b[u^l])%2==0 for u in range(16))
        fs.append((S,tuple((b[u]-b[u^l])//2 for u in range(16))))
    local=[sum(b[bits(x,S)] for S,b in fs) for x in range(1<<N)]
    acc=[0]*(1<<N)
    for p,y in G:
        prev=0
        for k in range(1<<N):
            x=k^(k>>1)
            if k:y^=1<<p[(x^prev).bit_length()-1]
            acc[x]+=local[y]
            prev=x
    assert all(z==576*sign(x) for x,z in enumerate(acc))
    assert sum(w for _,w in WORDS)==308
    M={}
    for x,w in WORDS:
        for p,b in G:
            y=b^sum(((x>>i)&1)<<j for i,j in enumerate(p))
            z=y^LEAF
            assert sign(y)==1 and sign(z)==-1
            M[y]=M.get(y,0)+w
            M[z]=M.get(z,0)-w
    assert sum(map(abs,M.values()))==78848
    ct=eq=hi=0
    for S in combinations(range(N),4):
        mass=[0]*16
        for x,w in M.items():mass[bits(x,S)]+=w
        q=sum(map(abs,mass))
        assert q<=16896
        ct+=1
        eq+=q==16896
        hi=max(hi,q)
    assert (ct,eq,hi,len(M))==(1365,112,16896,4608)
    print(f"primal words={len(acc)}, actions={len(G)}, range={min(acc)}:{max(acc)}")
    print(f"dual sets={ct}, tight={eq}, atoms={len(M)}, maximum={hi}/78848")

if __name__=="__main__":main()
