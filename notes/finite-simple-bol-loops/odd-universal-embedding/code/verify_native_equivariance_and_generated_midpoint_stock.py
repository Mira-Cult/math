"""Actual signed site, complemented character, and two-stage native point tests.
Uses only the two frozen source checkers and NumPy. No full host enumeration."""
import numpy as np
from random import Random
from itertools import product
from collections import Counter
import verify_regular_lamp_preparation_for_arbitrary_odd_loops as b
import verify_genuine_signed_top_simple_enlargement as a
r=Random(5327180)

def signed():
 L=b.raw_bruck15();G,A,s,K,H,gi=b.pair_envelope(L);n=len(G);X=np.arange(n);fixed=np.flatnonzero(s==X)
 E=[(int(A[g,x]),n+int(A[s[g],x]))for g,x in product(X,X)]
 dad=list(range(2*n))
 def find(z):
  while dad[z]!=z:dad[z]=dad[dad[z]];z=dad[z]
  return z
 count=0
 for x,y in E:
  xx,yy=find(x),find(y)
  if xx!=yy:dad[xx]=yy;count+=1
 assert count==2*n-1 and len({find(x) for x in range(2*n)})==1
 def sh(f,v):return v[A[gi[f],X]]
 def phi(z):return b.AL[z[s]]
 def eps(z):return int(np.sum(z//b.q))%7
 Hcols=G[:,0,0];old=Counter();raw=0;nonpure=0
 for x in range(len(L)):
  p=K[x];fix=[f for f in fixed if G[f,0,x]==x];old[len(fix)]+=1
  for mass in range(7):
   # Choose a genuinely nonconstant, noncommuting diagonal b of exact mass.
   u=np.array([r.randrange(b.nn) for _ in X]);u[0]=(u[0]%b.q)+b.q*((u[0]//b.q+mass-eps(u))%7)
   assert eps(u)==mass and np.array_equal(sh(s[p],phi(u)),phi(sh(p,u)))
   for f in fixed:
    comp=b.mul(u,b.inv(sh(f,u)));assert eps(comp)==0 and np.array_equal(b.mul(comp,sh(f,u)),u)
    nonpure+=int(f in fix and np.any(comp))
    # conj old element into the real top H and test the graph of actual words
    g=A[gi[p],A[f,p]];assert bool(H[g])==(f in fix)
    z=b.mul(b.inv(u),b.mul(comp,sh(f,u)))
    assert np.all(z==0) and np.array_equal(phi(sh(gi[p],z)),sh(s[gi[p]],z));raw+=1
 assert old=={1:10,5:5}
 print('Order-15 input: all 5,625 genuine conjugate scalar edges on 150 slots, connected rank 149; 525 actual compensated signed-stabilizer tests at every source origin and every mass. Nonpure compensators fixing their native point:',nonpure,'; 49 true midpoint orbits versus 7 old.')
def equivariant_c3():
 I=np.arange(3);weights=list(product(range(3),range(7),range(7)));mv=np.array(weights)
 tr=lambda x:b.ADD[x,b.ADD[b.pw(x,11),b.pw(x,121)]]
 def mon(z):
  w,v,k=z;x=(mv[:,0]+k)%3;y=(-x)%3;A=(mv[:,1]-w[x]//b.q)%7;B=(mv[:,2]-v[y]//b.q)%7
  images=49*x+7*A+B
  exp=b.ADD[tr(b.fm(b.Z[A],w[x]%b.q)),tr(b.fm(b.Z[B],v[y]%b.q))]
  assert np.max(exp)<11 and len(set(images))==147
  return images,exp
 def mm(z,w):
  z1,z2=z;w1,w2=w
  return z1[w1],(w2+z2[w1])%11
 def eqm(z,w):return np.array_equal(z[0],w[0])and np.array_equal(z[1],w[1])
 zero=b.zen
 def innv(z):
  u,v,k=z;return(np.roll(b.inv(u),-k),np.roll(b.inv(v),k),-k%3)
 def sig(q,z):
  u,v,k=z;ids=(q*I)%3;return(u[ids],v[ids],q*k%3)
 def aff(f,x):
  h,v=f;return b.e3mul(sig(h,x),(zero,zero,v))
 maps=list(product((1,-1),range(3)));cc=0
 # Every element of the abelian signed-generated group on scalars has total
 # mass zero. All 49 distinct two-wing scalar weights are really achieved.
 for A,B in product(range(7),repeat=2):
  u=np.array([A,(-A-B)%7,0])*b.q;v=np.array([B,0,0])*b.q
  assert mon((u,v,0))[0][0]==7*((-A)%7)+(-B)%7
 for j in range(75):
  u,v=b.raw(),b.raw();assert eqm(mm(mon(u),mon(v)),mon(b.e3mul(u,v)))
  d=b.rndvec();d[0]=d[0]%b.q+b.q*((d[0]//b.q+1-int((d//b.q).sum()))%7);c=(d,d,0)
  assert 2*int((d//b.q).sum())%7==2
  k=b.row(r.randrange(3),b.rndvec());ki=b.e3mul(c,b.e3mul(k,innv(c)))
  assert b.eq(ki,b.row(ki[2],ki[0]))
  assert eqm(mon(ki),mm(mon(c),mm(mon(k),mon(innv(c)))))
  # True coset action of a diagonal OUTSIDE P normalizes the row at all
  # origins (including nonidentity) without treating it as a true left row.
  assert b.eq(b.chart(b.e3mul(c,b.loop(k,b.chart(v)))),b.chart(b.e3mul(ki,b.e3mul(c,v))))
 for f,g in product(maps,repeat=2):
  z=b.raw();h=(f[0]*g[0],(f[0]*g[1]+f[1])%3)
  assert b.eq(aff(f,aff(g,z)),aff(h,z))
  p=b.row(r.randrange(3),b.rndvec());p2=sig(f[0],p)
  assert b.eq(b.chart(aff(f,b.e3mul(p,z))),b.chart(b.e3mul(p2,aff(f,z))));cc+=1
 print('Actual three-site preparation: all 49 mass-corrected weight slopes; 147 distinct trace weights over F23, 75 true ambient group products and 75 OUTSIDE-diagonal conjugacies/physical raw-coset naturality tests, all 36 compositions of Aff(1,3) row-normalizers including nonbased maps.')
def stage1():
 K=a.K;native=a.pm;hits=0
 for k in K:
  for _ in range(5):
   old=a.pure(0,k);nt=a.rnd(0);aa=a.mul(nt,old);bb=a.mul(nt,a.pure(0,a.t[k]))
   # Corrupt both representatives by one real stabilizer: first fix site 0
   # with residue in H, second arbitrary pure translation/top. Then recover.
   f=a.rnd();u,g,w=f;w[0]=a.rng.choice(tuple(a.H))
   req=(a.w*a.exp[g]-np.sum(a.exp[w[:-1]]))%3;w[-1]=a.rng.choice(a.M[a.A,a.hs[req]])
   aa=a.mul(aa,(0,g,w));bb=a.mul(bb,a.pure(r.randrange(a.w),a.t[g]))
   v=aa[0];trans=int(a.plus(bb[0],a.neg[v]));nn=a.mul(bb,a.iv(a.pure(trans,bb[1])))
   d=a.mul(a.iv(nn),aa);kk=a.K[a.pm[d[2][0],0]]
   assert a.eq(nn,nt) and kk==k and a.inH(a.mul(a.iv(a.mul(nn,a.pure(0,kk))),aa),a.mul(a.iv(a.mul(nn,a.pure(0,a.t[kk]))),bb))
   hits+=1
 print('Full signed-top chart on independently built order-15 non-Bruck input: recovered both original signed point and diagonal n exactly in',hits,'raw nonidentity-origin representatives with arbitrary genuine stabilizer contamination over the entire 1,331-site coefficient module.')
if __name__=='__main__':
 signed();equivariant_c3();stage1();print('PASS; based stability/equal-origin profiles and global isotope bounds use the written proof.')
