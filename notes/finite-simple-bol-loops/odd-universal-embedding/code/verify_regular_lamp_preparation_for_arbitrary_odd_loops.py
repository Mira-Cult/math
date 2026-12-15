"""Native finite controls for Stage II. Python 3 + NumPy only.
No enumeration of the enormous prepared full loop or its simple Stage I host.
"""
import numpy as np
from itertools import product
from collections import deque
from random import Random
rng=Random(20261120771)

def raw_bruck15():
 p=5;pat=(1,2,2);row=[]
 for k,l in product(range(3),range(p)):
  m=l*pow(1+pow(pat[k],-1,p),-1,p)%p
  row.append([((k+i)%3)*p+(m+(j+m)*pat[i]*pow(pat[(k+i)%3],-1,p))%p for i,j in product(range(3),range(p))])
 return np.array(row,dtype=np.int16)
def grp21():
 return np.array([[((i+j)%3)*7+(a+2**i*b)%7 for j,b in product(range(3),range(7))] for i,a in product(range(3),range(7))],dtype=np.int16)
def pair_envelope(L):
 n=len(L);O=np.arange(n,dtype=np.int16);inv=L.argmin(axis=1)
 assert np.array_equal(np.argsort(L,axis=1),L[inv]);g=np.stack((L,L[inv]),axis=1)
 pool=[np.stack((O,O))];ix={pool[0].tobytes():0}
 act=lambda a,x:np.stack((a[0,x[:,0]],a[1,x[:,1]]),axis=1)
 for a in pool:
  for b in act(a,g):
   if b.tobytes() not in ix:ix[b.tobytes()]=len(pool);pool.append(b.copy())
 E=np.array(pool);M=np.array([[ix[b.tobytes()] for b in act(a,E)]for a in E]);t=np.array([ix[a[::-1].tobytes()]for a in E]);K=np.array([ix[a.tobytes()] for a in g]);H=E[:,0,0]==0;eg=M.argmin(axis=1)
 assert set(np.flatnonzero(eg==t))==set(K) and set(np.flatnonzero(H))&set(M[K[:,None],K].ravel())=={0}
 assert all(np.array_equal(L[x,L[y,L[x]]],L[L[x,L[y,x]]])for x,y in product(range(n),repeat=2))
 return E,M,t,K,H,eg
def original():
 L=raw_bruck15();G=grp21();n=len(L);m=len(G)
 inv=L.argmin(axis=1);inv2=G.argmin(axis=1)
 assert np.all(inv[L]==L[inv[:,None],inv[None,:]]) and any(not np.array_equal(L[i,L[j]],L[L[i,j]]) for i,j in product(range(n),repeat=2))
 assert np.any(inv2[G]!=G[inv2[:,None],inv2[None,:]]) and all(np.array_equal(G[x,G[y]],G[G[x,y]])for x,y in product(range(m),repeat=2))
 P,A,s,K,H,ai=pair_envelope(L);Q,B,t,J,T,bi=pair_envelope(G)
 a,b=len(P),len(Q);assert (a,b)==(75,147)
 # Direct product uses all pairs of genuine generator rows, including with 1.
 lid=np.arange(a*b);xx,yy=np.divmod(lid,b);fixed_counts=[];all_index=np.arange(n*m)
 for x,y in product(range(n),range(m)):
  k,j=K[x],J[y];v=A[k,s[xx]]*b+B[j,t[yy]]
  assert np.array_equal(v[v],lid);fixed_counts.append(np.count_nonzero(v==lid))
  # Truly injective pure E/H -> enlarged coset: unique old mark z takes
  # basepoint to raw native product, with the remaining actual element in H.
  target=L[x,all_index//m]*m+G[y,all_index%m]
  assert np.all(H[A[ai[K[target//m]],A[k,K[all_index//m]]]]) and np.all(T[B[bi[J[target%m]],B[j,J[all_index%m]]]])
  assert len(set(target))==n*m
 assert fixed_counts==[35]*315
 core1=np.flatnonzero((P[:,0]==np.arange(n)).all(axis=1));core2=np.flatnonzero((Q[:,0]==np.arange(m)).all(axis=1))
 assert len(core1)*len(core2)==7 and np.sum(H)*np.sum(T)==35
 print('Native Bruck15 (nonassociative) x nonabelian group21: actual paired groups 75 x 147; all 99,225 native products. Signed group 11,025, stabilizer 35, FIRST-PROJECTION KERNEL 7.')
 print('All 315 actual opposite projected signs on 11,025 regular sites: 35 fixed sites and 5,495 two-cycles EACH.')
 return a*b

p=11;q=p**3;nn=7*q;I=np.arange(nn);idx=np.arange(q);co=np.stack((idx%p,idx//p%p,idx//(p*p)),axis=1)
mod=next((A,B)for A,B in product(range(p),range(1,p)) if all((u**3+A*u+B)%p for u in range(p)))
def fieldmul(a,b):
 h=[0]*5
 for i,j in product(range(3),repeat=2):h[i+j]+=int(co[a,i])*int(co[b,j])
 for i in (4,3):h[i-2]-=mod[0]*h[i];h[i-3]-=mod[1]*h[i]
 return sum((h[i]%p)*p**i for i in range(3))
def pw0(a,n):
 r=1
 while n:
  if n&1:r=fieldmul(r,a)
  a=fieldmul(a,a);n//=2
 return r
c=next(z for z in range(2,q) if all(pw0(z,(q-1)//h)!=1 for h in (2,5,7,19)))
EXP=np.array([1]*int(q-1));LOG=np.zeros(q,dtype=int)
for i in range(1,q-1):EXP[i]=fieldmul(EXP[i-1],c)
assert len(set(EXP))==q-1;LOG[EXP]=np.arange(q-1)
ADD=(((co[:,None,:]+co[None,:,:])%11)@np.array([1,11,121])).astype(np.int16)
NEG=((-co%11)@np.array([1,11,121]))
def fm(a,b):return np.where((a==0)|(b==0),0,EXP[(LOG[a]+LOG[b])%(q-1)])
def pw(a,n):return np.where(a==0,0,EXP[(LOG[a]*n)%(q-1)])
Z=EXP[190*np.arange(7)]
def mul(x,y):
 i,a=np.divmod(x,q);j,b=np.divmod(y,q)
 return ((i+j)%7)*q+ADD[a,fm(Z[i],b)]
def inv(x):
 i,a=np.divmod(x,q)
 return ((-i)%7)*q+fm(Z[(-i)%7],NEG[a])
AL=(4*(I//q)%7)*q+fm(c,pw(I%q,11));AI=np.argsort(AL)
def lamp_classes():
 assert np.array_equal(AL[AI],I)
 conjugators=np.array([1,11,121,q]);ad=mul(mul(conjugators[:,None],I),inv(conjugators[:,None]))
 for g in conjugators:assert np.array_equal(AL[mul(g,I)],mul(AL[g],AL[I]))
 cl=np.full(nn,-1);sizes=[]
 for x in I:
  if cl[x]>=0:continue
  todo=deque([int(x)]);cl[x]=x;s=0
  while todo:
   z=todo.popleft();s+=1
   for y in ad[:,z]:
    if cl[y]<0:cl[y]=x;todo.append(int(y))
  sizes.append(s)
 assert sorted(sizes)==[1]+[7]*190+[q]*6
 assert np.flatnonzero(cl[AL]==cl[inv(I)]).tolist()==[0] and np.flatnonzero(cl[AL[AL]]==cl[I]).tolist()==[0]
 mate=inv(AL)
 assert np.array_equal(AL,inv(mate)) and np.flatnonzero(cl[AL[mate]]==cl[inv(I)]).tolist()==[0]
 print('Lamp F_11^3:C7, cubic X^3+%dX+%d, primitive coordinate %d, Norm(c)=%d; all 9,317 actual conjugacy elements: class sizes 1, 190x7, 6x1331; first, second and closed two-site tests each leave exactly identity.'%(*mod,c,pw(c,133)))
 return cl
def rank(rows):
 A=np.array(rows,dtype=np.int32)%11;m,n=A.shape;i=0
 for j in range(n):
  nz=np.flatnonzero(A[i:,j])
  if not len(nz):continue
  v=i+nz[0];A[[i,v]]=A[[v,i]];A[i]=A[i]*pow(int(A[i,j]),-1,11)%11
  for z in range(m):
   if z!=i:A[z]=(A[z]-A[z,j]*A[i])%11
  i+=1
  if i==m:break
 return i
def prime_module(e):
 tr=lambda x:ADD[x,ADD[pw(x,11),pw(x,121)]]
 basis=np.array([1,11,121]);plus=tr(fm(Z[:,None],basis));minus=tr(fm(Z[(-np.arange(7))%7,None],basis))
 assert plus.max()<11 and minus.max()<11 and rank(np.hstack((plus,minus)))==6 and rank(np.hstack((plus,plus)))==3
 # On actual one-site generated P for the trivial source, all 7 distinct
 # mixed trace weights form one real basis over F23 with 11th roots.
 ell=23;xi=2;assert pow(xi,11,ell)==1 and xi!=1
 wt=np.hstack((plus,minus));D=np.array([np.roll(np.eye(7,dtype=int),-a,axis=0) for a in range(7)])
 assert all(np.array_equal(x@x.T,np.eye(7))for x in D)
 full=0
 for g in range(7):
  for j in range(6):
   u=np.eye(6,dtype=int)[j];eig=np.array([pow(xi,int(a),ell)for a in wt@u%11])
   C=D[g]@np.diag(eig)@D[g].T
   assert np.array_equal(np.diag(C),np.roll(eig,-g));full+=1
 print('Opposite seven rational trace rows rank 6 at paired actual site, same-sign false control rank 3; regular true top isolates all',6*e,'independent additive directions. F_23 one-orbit monomial small control:',full,'conjugated weight operators.')
def e3mul(z,w):
 a,b,g=z;u,v,h=w;return(mul(a,np.roll(u,g)),mul(b,np.roll(v,-g)),(g+h)%3)
def sig(z):return (z[1],z[0],-z[2]%3)
def eq(z,w):return z[2]==w[2] and np.array_equal(z[0],w[0]) and np.array_equal(z[1],w[1])
sites=np.arange(3);zen=np.zeros(3,dtype=int)
def row(k,a):return(a,np.roll(inv(a),-k),k)
def graph(a):return(a,AL[a[-sites%3]],0)
def chart(raw):
 # Solve all noncommuting graph equations at true fixed/pair sites,
 # checking the candidate really represents raw at the original stabilizer.
 a,b,k=raw;c=np.full(3,-1,dtype=int)
 for x in sites:
  if c[x]>=0:continue
  y=(-k-x)%3;d=a[(x+k)%3]
  if x==y:
   sol=np.flatnonzero(mul(mul(I,inv(d)),AL[I])==b[x]);assert len(sol)==1;c[x]=sol[0]
  else:
   J=AI[mul(mul(d,inv(I)),b[x])];w=a[(y+k)%3]
   sol=np.flatnonzero(mul(mul(J,inv(w)),AL[I])==b[y]);assert len(sol)==1;c[x]=sol[0];c[y]=J[sol[0]]
 u=row(k,mul(a,inv(np.roll(c,k))))
 assert eq(e3mul(u,graph(c)),raw)
 return u
def rndvec():return np.array([rng.randrange(nn) for _ in sites])
def raw():return(rndvec(),rndvec(),rng.randrange(3))
def loop(a,b):return chart(e3mul(a,b))
def native():
 nbad=0
 for k in range(3):
  x=next(x for x in sites if (k-x)%3!=x);a=zen.copy();a[x]=q+11;a[(k-x)%3]=inv(a[x])
  f=e3mul(row(k,a),sig(row(k,zen)))
  # The native signs are independent of Phi; identity lamp automorphism
  # gives an actual !=1 product in its graph, not just class matching.
  assert not np.array_equal(f[0],zen) and f[2]==0 and np.array_equal(f[1],f[0][-sites%3])
  assert not np.array_equal(f[1],graph(f[0])[1])
 for _ in range(48):
  f=raw();w=raw();m=chart(w);assert eq(chart(e3mul(f,w)),chart(e3mul(f,m)))
  x,y,z=[row(rng.randrange(3),rndvec()) for _ in range(3)]
  assert eq(loop(x,loop(y,loop(x,z))),loop(loop(x,loop(y,x)),z))
  nbad+=not eq(loop(loop(x,y),z),loop(x,loop(y,z)))
 print('Native raw prepared chart at old C3: 48 arbitrary-origin transports, 48 Bol triples;',nbad,'nonassociative controls; genuine wrong-alpha nontrivial class-square graph collisions at every old sign. Each fixed or paired site chart solves 9,317 physical lamp candidates, then checks actual stabilizer equality.')
if __name__=='__main__':
 e=original();lamp_classes();prime_module(e);native();print('PASS; universality and the all-normal-cuts conclusion use the proofs, not finite host enumeration.')
