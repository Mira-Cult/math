"""Finite true coset action for the coupled balanced construction, not an
enumeration of its huge host. Coordinates are input-indexed maps on V x P."""
from itertools import product
from collections import Counter
import numpy as np
from random import Random
rng=Random(56187)
F=list(product(range(5),repeat=3));N=125
def idf(z):return int((int(z[0])%5)*25+(int(z[1])%5)*5+int(z[2])%5)
def mulf(a,b):
    z=np.convolve(F[a][::-1],F[b][::-1]).copy()
    for i in (4,3):z[i-3]-=z[i];z[i-2]-=z[i]
    return idf(z[:3][::-1])
fm=np.array([[mulf(a,b) for b in range(N)] for a in range(N)])
fa=np.array([[idf(np.array(F[a])+F[b]) for b in range(N)] for a in range(N)])
neg=np.argmin(fa,axis=1)
def powf(a,k):
    x=1
    while k:
        if k&1:x=fm[x,a]
        a=fm[a,a];k//=2
    return x
z=powf(5,4);assert z!=1 and powf(z,31)==1
PE=list(product(range(3),range(31)));u=len(PE);all_p=np.arange(u)
def mp(x,y):
    j,a=PE[x];k,b=PE[y];return ((j+k)%3)*31+(a+pow(5,j,31)*b)%31
M=np.array([[mp(x,y) for y in range(u)]for x in range(u)]);inv=M.argmin(axis=1);sq=M[all_p,all_p];rt=np.argsort(sq)
ac=np.array([[fm[powf(z,a),powf(x,5**j)] for x in range(N)]for j,a in PE]); coords=np.arange(N)
assert len(np.unique(ac,axis=0))==u and all(np.array_equal(ac[M[p]],ac[p,ac]) for p in all_p)
assert len(set(fm[powf(z,i),1] for i in range(31)))==31 and (5**1-1)%31 and (5**2-1)%31
# all 31 translations in P' are forced by a single genuine commutator
assert len({M[inv[31],M[inv[a],M[31,a]]]for a in range(31)})==31

def pure(v=0,p=0):return (v,p,np.full(N,p))
e=pure()
def base(x):return fa[x[0],ac[x[1]]]
def mul(x,y):return (fa[x[0],ac[x[1],y[0]]],M[x[1],y[1]],M[x[2][base(y)],y[2]])
def iv(x):
    p=inv[x[1]];v=neg[ac[p,x[0]]];return(v,p,inv[x[2][fa[v,ac[p]]]])
def eq(x,y):return x[0]==y[0] and x[1]==y[1] and np.array_equal(x[2],y[2])
def inH(a,b):return a[0]==0 and np.all(b[2]==b[1]) and a[2][0]==b[1]
def randY():
    v=rng.randrange(N);p=rng.randrange(u);arr=np.array([rng.randrange(u) for _ in coords]);arr[-1]=(N*(p//31)-sum(arr[:-1]//31))%3*31+arr[-1]%31
    return(v,p,arr)
def kernel_word():
    x=randY();a=x[2].copy();a[-1]=(0-sum(a[:-1]//31))%3*31+a[-1]%31;return(0,0,a)
def mark(a,b):
    # d_z^{-1}(a,b) in H iff u_B(beta^{-1}0) k^{-1}u_A(0)=k,
    # and the affine translation of (v,k) is then uniquely prescribed.
    y=iv(b);pre=base(y)[0];s=int(b[2][pre]);d=int(a[2][0]);k=M[s,rt[M[inv[s],d]]]
    j=fa[a[0],neg[ac[k,pre]]];out=mul(pure(j,k),y)
    assert inH(mul(iv(out),a),mul(out,b))
    return out
def loop(x,y):return mark(mul(x,y),mul(iv(x),iv(y)))
def main():
    # Entire diagonal P loop and its actual group square map.
    L=M[all_p[:,None],M[sq[None,:],all_p[:,None]]];L=rt[L]
    assert all(np.array_equal(np.sort(L[:,i]),all_p) for i in all_p)
    assert np.all(inv[L]==L[inv[:,None],inv[None,:]])
    assert all(np.array_equal(L[a,L[b,L[a]]],L[L[a,L[b,a]]]) for a,b in product(all_p,repeat=2))
    noncom=np.count_nonzero(L!=L.T);na=sum(np.count_nonzero(L[L[a,b]]!=L[a,L[b]]) for a,b in product(all_p,repeat=2))
    assert noncom and na
    c=1;fixed=[p for p in all_p if M[c,p]==M[p,c]];assert len(fixed)==31 and 0 in fixed
    print('P=C31:C3 on true F125 over F5; exact irreducible 3-dimensional action of all 93. Source Bruck loop: all',u**3,'Bol triples,',noncom,'noncommuting ordered pairs and',na,'nonassociative triples; true diagonal-derived conjugator fixes',len(fixed),'of 93 original labels and moves',u-len(fixed),'.')
    for a,b in product(all_p,repeat=2):
        # distinct diagonal positions; author control all native inclusion products
        x,y=pure(0,a),pure(0,b);assert eq(loop(x,y),pure(0,L[a,b]))
    branch=0;different=0;nontrivial=0;correlated=0
    for i in range(1800):
        a,b,c=randY(),randY(),randY()
        assert eq(mul(mul(a,b),c),mul(a,mul(b,c))) and eq(mul(iv(a),a),e)
        d=mark(a,b);bb=mul(d,b);assert inH(mul(iv(d),a),bb)
        s=int(b[2][base(iv(b))[0]]);t=int(a[2][0]);branch+=M[s,t]!=M[t,s]
        # s k^-1 t=k must have ONE true P-solution, even for noncommuting s,t.
        h=all_p[M[s,M[inv,t]]==all_p];assert h.tolist()==[bb[1]]
        assert eq(loop(a,loop(b,loop(a,c))),loop(loop(a,loop(b,a)),c))
        different+=not eq(loop(loop(a,b),c),loop(a,loop(b,c)))
        # arbitrary actual conjugate-origin sharp chart: transport coset by actual raw pairs
        x,y=randY(),randY();z1,z2=randY(),randY();target=mark(x,y);left=mark(mul(z1,x),mul(z2,y))
        assert eq(mark(mul(z1,target),mul(z2,iv(target))),left)
        # New H is NOT exact/product: prescribe all first-slot at zero via a balanced word
        a0=randY();p=rng.randrange(u);arr=a0[2].copy();arr[0]=p;arr[-1]=(N*(a0[1]//31)-sum(arr[:-1]//31))%3*31+arr[-1]%31;a0=(0,a0[1],arr)
        b0=pure(rng.randrange(N),p);assert inH(a0,b0)
        correlated+=not inH(a0,e) and not inH(e,b0)
        nontrivial+=a0[1]!=p and a0[1]!=0
    print('True balanced host Y; degree',N,'* 31 * 93^125. All',u*u,'native subloop products; 1,800 raw charts, all 93 possible scalar tops checked each,',branch,'with noncommuting scalar inputs. 1,800 native Bol triples and',different,'nonassociative controls;',correlated,'genuinely coupled stabilizer pairs with both single slots forbidden and',nontrivial,'nonidentity top/evaluation mismatches.')
    # Midcut: enumeration of all subspaces of (F31)^2 and actual h,t; then full top forces all.
    Fp=31;lines=[frozenset((a,a*m%31)for a in range(31)) for m in range(31)]+[frozenset((0,a)for a in range(31))]
    signed=lambda V:frozenset((y,x)for x,y in V)==V
    norm=lambda V:frozenset((5*x%31,25*y%31)for x,y in V)==V
    assert not any(signed(V) and norm(V) for V in lines)
    head=[(a,b,h)for a in range(31)for b in range(31)for h in range(3)]
    for I,B,U in [([x for x in head if x==(0,0,0)],1,1),([x for x in head if x[2]==0],31,31),(head,31,93)]:
        fix=sum(a==b and h==0 for a,b,h in I);assert 93*fix%len(I)==0
        assert 93*fix//len(I)==93//U
        print(' full preimage of signed-normal top I size',len(I),'literal upper-cut fixed/stabilizer ratio',93*fix//len(I),'(1 only for full D)')
    # Negate the relation on the nonidentity *abelian* group C3: now a whole
    # inverse-conjugate diagonal enters; a zero group-theoretic phase is not enough.
    assert all(sum((s+k+t)%3==k for k in range(3)) in (0,3) for s,t in product(range(3),repeat=2))
    print('Incorrect inverse coupling over actual C3 has zero or three completions, not one.')
def native15():
    p=5;q=3;U=[1,2,2];n=15;L=[]
    for k,l in product(range(q),range(p)):
        m=l*pow(1+pow(U[k],-1,p),-1,p)%p
        L.append([p*((k+i)%3)+(m+(j+m)*U[i]*pow(U[(i+k)%3],-1,p))%p for i,j in product(range(q),range(p))])
    L=np.array(L,dtype=np.int16);perm=[L[0]];seen={L[0].tobytes():0}
    for f in perm:
        for g in f[L]:
            key=g.tobytes()
            if key not in seen:seen[key]=len(perm);perm.append(g.copy())
    perm=np.array(perm);N0=len(perm);mat=np.array([[seen[h.tobytes()]for h in f[perm]] for f in perm]);jj=np.arange(N0)
    root=np.argsort(mat[jj,jj]);lab=np.array([seen[l.tobytes()]for l in L]);sq0=mat[lab,lab]
    assert len(perm)==75 and np.array_equal(root[mat[lab[:,None],mat[sq0[None,:],lab[:,None]]]],lab[L])
    a=L.argmin(axis=1);assert np.array_equal(a[L],L[a[:,None],a[None,:]]) and np.any(L!=L.T)
    print('Nonassociative odd Bruck source of order 15: all 225 actual rows/products as marks in the diagonal odd group folder of native LMlt size 75; not just its associated shadow.')
if __name__=='__main__':main();native15()
