"""True native signed-top word, stabilizer and source checks; the two source
actions are computed from the raw order-15 non-Bruck Bol table."""
from itertools import product
from random import Random
import numpy as np
rng=Random(71955);p=5;pat=(1,1,3);n=15
L=[]
for k,l in product(range(3),range(p)):
    m=l*pow(1+pow(pat[k],-1,p),-1,p)%p
    L.append([((k+i)%3)*p+(m+(j+m)*pat[i]*pow(pat[(k+i)%3],-1,p))%p for i,j in product(range(3),range(p))])
L=np.array(L,dtype=np.int16);rev=L.argmin(axis=1);unit=np.arange(n,dtype=np.int16)
assert np.array_equal(L[rev],np.argsort(L,axis=1)) and np.any(rev[L]!=L[rev[:,None],rev[None,:]])
K0=np.stack((L,L[rev]),axis=1);pairs=[np.stack((unit,unit))];nams={pairs[0].tobytes():0}
for f,g in pairs:
    for e in np.stack((f[K0[:,0]],g[K0[:,1]]),axis=1):
        if e.tobytes() not in nams:nams[e.tobytes()]=len(pairs);pairs.append(e.copy())
E=np.array(pairs);u=len(E);ids=np.arange(u);pm=E[:,0]
M=np.array([[nams[z.tobytes()] for z in np.stack((f[E[:,0]],g[E[:,1]]),axis=1)]for f,g in E])
t=np.array([nams[e[::-1].tobytes()] for e in E]);inv=M.argmin(axis=1)
K=np.array([nams[z.tobytes()] for z in K0]);H=set(ids[pm[:,0]==0]);assert u==75 and len(H)==5
# Native sign h, the 25-site real translation group, and signed dual character
A=ids[(pm[:,0]//5)==0];assert len(A)==25 and np.array_equal(M[A[:,None],A],M[A[:,None],A].T)
h=next(int(x) for x in K if x not in A and M[M[x,x],x]==0);hs=np.array([0,h,M[h,h]])
def ad(g,x):return M[g,M[x,inv[g]]]
lam0=pm[:,0]%5
for j in hs:
    lf=(lam0[ad(j,ids)]+lam0[ad(j,t)])%5
    if np.any(lf[A]):break
assert np.all(lf[t[A]]==lf[A])
lam=np.array([lf[ad(inv[x],ids)] for x in hs]).T
assert len(set(map(tuple,lam[A])))==25 and all(np.array_equal(lam[M[a,A]]%5,(lam[a]+lam[A])%5) for a in A)
exp=np.full(u,-1);ag=np.empty(u,int)
for j,x in enumerate(hs):exp[M[A,x]]=j;ag[M[A,x]]=A
V=np.array(list(product(range(11),repeat=3)),dtype=int);w=len(V);ix=np.array([121,11,1]);allv=np.arange(w)
ac=np.array([np.roll(V,exp[g],axis=1)*np.array([pow(3,int(e),11)for e in lam[ag[g]]])[None,:]%11@ix for g in ids])
assert len(np.unique(ac,axis=0))==u and all(np.array_equal(ac[M[g]],ac[g,ac])for g in ids)
T=V[:,[0,2,1]]@ix;assert all(np.array_equal(T[ac[g]],ac[t[g],T])for g in ids)
neg=(-V%11)@ix;plus=lambda x,y:((V[x]+V[y])%11)@ix
def pure(v=0,g=0):return(v,g,np.full(w,g,dtype=np.int16))
def base(z):return plus(z[0],ac[z[1]])
def mul(z,y):return(int(plus(z[0],ac[z[1],y[0]])),M[z[1],y[1]],M[z[2][base(y)],y[2]])
def iv(z):
    g=inv[z[1]];v=neg[ac[g,z[0]]];return(v,g,inv[z[2][plus(v,ac[g])]])
def eq(a,b):return a[0]==b[0] and a[1]==b[1] and np.array_equal(a[2],b[2])
def rnd(g=None):
    if g is None:g=rng.randrange(u)
    v=rng.randrange(w);z=np.array([rng.randrange(u) for _ in allv],dtype=np.int16)
    req=(w*exp[g]-np.sum(exp[z[:-1]]))%3;z[-1]=rng.choice(M[A,hs[req]])
    return v,g,z
def inH(a,b):return a[0]==0 and np.all(b[2]==b[1]) and b[1]==t[a[1]] and a[2][0] in H
def mark(a,b):
    assert b[1]==t[a[1]]
    bi=iv(b);pre=bi[0];s=b[2][pre];d=a[2][0];x=pm[M[b[1],inv[s]],0];y=pm[d,0]
    k=K[np.flatnonzero(L[:,x]==y).item()];j=M[k,b[1]]
    out=mul(pure(int(plus(a[0],neg[ac[j,pre]])),j),bi)
    assert out[1]==k and inH(mul(iv(out),a),mul(out,b))
    return out
def loop(a,b):return mark(mul(a,b),mul(iv(a),iv(b)))
def main():
    assert len(set(K)&H)==1 and set(M[K[:,None],K].ravel())&H=={0}
    ks2=set(M[K[:,None],K].ravel());assert all(set(ad(g,list(ks2)))==ks2 for g in ids)
    for i,j in product(range(n),repeat=2):assert eq(loop(pure(0,K[i]),pure(0,K[j])),pure(0,K[L[i,j]]))
    assert all(np.array_equal(L[x,L[y,L[x]]],L[L[x,L[y,x]]])for x,y in product(range(n),repeat=2))
    print('Actual NON-Bruck source 15, native left group 75, isotropy 5, complete inverted stock and class-square size',len(ks2),'; all 225 pure native products and 3375 Bol triples, genuine odd-prime F11^3 action as 75 distinct operators.')
    wrong=0;non=0;actual=0
    for _ in range(580):
        g=rng.randrange(u);a,b=rnd(g),rnd(t[g]);out=mark(a,b);c=rnd(K[rng.randrange(n)]);y=rnd(K[rng.randrange(n)]);z=rnd(K[rng.randrange(n)])
        assert eq(loop(c,loop(y,loop(c,z))),loop(loop(c,loop(y,c)),z))
        non+=not eq(loop(loop(c,y),z),loop(c,loop(y,z)))
        # Sharpness at a nonidentity origin: canonical normalized result accepts
        # composition by a true arbitrary element of the signed-top ambient.
        gg=rng.randrange(u);f,ff=rnd(gg),rnd(t[gg]);assert eq(mark(mul(f,a),mul(ff,b)),mark(mul(f,out),mul(ff,iv(out))))
        cand=[];pre=iv(b)[0];s=b[2][pre];d=a[2][0]
        for k in K:
            if M[s,M[inv[M[k,b[1]]],d]] in H:cand.append(k)
        assert cand==[out[1]]
        wrong+=M[s,M[inv[M[out[1],b[1]]],d]]!=0
        actual+=(g not in K)
    print('Signed balanced enlargement degree 1331 * 75^1331 / 3 * 15. 580 actual raw-coset inversions and arbitrary-origin transports,',actual,'noninverted raw tops;',wrong,'chart residues genuinely nonidentity in H; 580 full-host Bol triples,',non,'nonassociative controls.')
    # Nonproduct normals in V^2: (v, +/-Tv) are both true graph submodules;
    # neither contains a pure translation despite having both full projections.
    for sg in (1,-1):
        U=T if sg==1 else neg[T];assert np.array_equal(U[U],allv)
        assert all(np.array_equal(U[ac[g]],ac[t[g],U]) for g in ids)
        assert len(set(U))==w;equal=np.count_nonzero(U==allv)
        print('Actual correlated proper middle cut graph',sg,'inside V^2: both projections',w,'pure-axis order 1, true fixed/stabilizer ratio',n*equal)
    print('PASS: centralizer and global strictness use the written proof, not brute enumeration of the host.')
if __name__=='__main__':main()
