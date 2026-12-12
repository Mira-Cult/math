# Finite syntax sanity check. Relations are represented as sets of satisfying tuples.
from itertools import product
from math import isqrt
def atom(a,b): return ('<',a,b)
def eq(a,b): return ('=',a,b)
def neg(a): return ('!',a)
def quant(a,j,h,p):return (a,j,h,p)
def conj(a,*b):
    for q in b: a=('&',a,q)
    return a
def disj(a,*b):
    for q in b: a=('|',a,q)
    return a
def inside(x):
    return conj(atom('0',x),atom(x,'N'))
def formula(n,t):
    D=isqrt(n*t)
    q,r=divmod(n-1,2*D)
    def H(x,y,k,z):
        if k==0: return neg(atom(y,x))
        h=min(t,k)
        return quant('E',z,h,conj(atom(z,y),H(x,z,k-h,y if y!="N" else "x")))
    def length(x,y):
        return conj(H(x,y,D,'z'),neg(H(x,y,D+1,'z')))
    def R(x,y,i):
        z='z'
        if i==0: return conj(inside(x),atom(y,'N'),H('0',y,r+1,z),disj(length(x,y),length(y,x)))
        guard=disj(eq(z,x),eq(z,'0'),eq(z,'N'))
        test=disj(conj(eq(z,'0'),atom(x,y)),conj(eq(z,'N'),atom(y,x)),eq(x,z))
        return conj(inside(x),quant('A',z,1,disj(neg(guard),quant('E',x,1,conj(R(y,x,i-1),test)))))
    if q==0: return H('0','N',n+1,'z'),q,r,D
    return quant('E','x',1,quant('E','y',1,R('x','y',q))),q,r,D
def table(phi,N):
    kind=phi[0]
    args=phi[1:]
    rng=range(N+1)
    coords=lambda V:product(rng,repeat=len(V))
    if kind in ('<','='):
        V=''.join(sorted(set(args)&set('xyz')))
        def val(a,u): return 0 if a=='0' else N if a=='N' else u[V.index(a)]
        a,b=args
        return V,{u for u in coords(V) if (val(a,u)<val(b,u) if kind=='<' else val(a,u)==val(b,u))},1
    if kind=='!':
        V,S,L=table(args[0],N)
        return V,set(coords(V))-S,L+1
    if kind in ('&','|'):
        V,S,L=table(args[0],N)
        W,T,K=table(args[1],N)
        U=''.join(sorted(set(V+W)))
        def extend(V,S):
            if U==V: return S
            return {u for u in coords(U) if tuple(u[U.index(x)] for x in V) in S}
        s,t=extend(V,S),extend(W,T)
        return U,s&t if kind=='&' else s|t,L+K
    x,k,child=args
    V,S,L=table(child,N)
    j=V.index(x)
    U=V.replace(x,'')
    counts={u:0 for u in coords(U)}
    for v in S:
        counts[v[:j]+v[j+1:]]+=1
    return U,{u for u,c in counts.items() if (c>=k if kind=='E' else c>N+1-k)},1+L
cases=0
for n,t in [(n,t) for n in range(1,11) for t in range(1,n+1)]+[(17,1),(19,1),(21,1),(23,1),(31,2),(37,1)]:
    phi,q,r,D=formula(n,t)
    for N in [n,n+1]:
        variables,sat,size=table(phi,N)
        assert not variables and bool(sat)==(N>=n+1),(n,t,N,sat)
        ce=lambda r:-(-r//t)
        expected=17+4*ce(D)+4*ce(D+1)+2*ce(r+1)+13*q if q else 2+2*ce(n+1)
        assert size*size*t<=56**2*n
        assert size==expected,(size,expected)
        cases+=1
print(cases,'checked')
