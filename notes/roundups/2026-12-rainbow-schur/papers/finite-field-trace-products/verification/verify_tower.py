"""Direct line-hyperplane trace product controls in quadratic towers."""
from itertools import product

def field(p,n):
    Q=p**n
    q=p
    def digits(x):
        s=[]
        for _ in range(n):
            s.append(x%p)
            x//=p
        return s
    def enc(s):
        t=0
        for a in reversed(s):t=p*t+a
        return t
    # Test that X generates every nonzero residue, which also proves that
    # the monic modulus is irreducible, without a separate irreducibility oracle.
    for f in product(range(p),repeat=n):
        if not f[0]:continue
        def step(x):
            s=digits(x)
            a=s[-1]
            return enc([(b-a*g)%p for b,g in zip([0]+s[:-1],f)])
        seq=[1]
        x=step(1)
        while x not in (0,1) and len(seq)<Q-1:
            seq.append(x)
            x=step(x)
        if x==1 and len(seq)==Q-1:
            assert len(set(seq))==Q-1
            return q,f,seq,digits,enc
    raise AssertionError("missing primitive polynomial")


def check(p,m):
    q,f,seq,digits,enc=field(p,2*m)
    Q,N=q**(2*m),len(seq)
    logs={x:i for i,x in enumerate(seq)}
    dd=[digits(x) for x in range(Q)]
    def add(*xs):
        return enc([sum(s)%p for s in zip(*(dd[x] for x in xs))])
    def mul(x,y):
        return seq[(logs[x]+logs[y])%N] if x and y else 0
    def pow_(x,e):
        return seq[(logs[x]*e)%N] if x else 0
    def sigma(x):return add(x,pow_(x,q**m))
    def trace(x):return add(*(pow_(x,q**j) for j in range(m)))
    E=sorted(x for x in range(Q) if pow_(x,q**m)==x)
    assert len(E)==q**m
    ix={x:i for i,x in enumerate(E)}
    directions={tuple(sorted(mul(a,u) for a in range(p))) for u in E if u}
    lines={tuple(sorted(ix[add(x,u)] for u in U)) for U in directions for x in E}
    hypers=set()
    for a in E:
        if not a:continue
        vals=[trace(mul(a,y)) for y in E]
        assert all(v<p for v in vals)
        for b in range(p):
            hypers.add(sum(1<<i for i,v in enumerate(vals) if v==b))
    assert len(lines)==len(directions)*(len(E)//q)
    assert len(hypers)==len(directions)*q
    g=[ix[sigma(x)] for x in seq]
    r=g[::-1]
    flags=[1<<j for j in range(len(E))]
    for j,c in enumerate(seq):
        adj=[0]*len(E)
        ys=r[N-1-j:]+r[:N-1-j]
        for u,v in zip(g,ys):adj[u]|=flags[v]
        for U in lines:
            mask=0
            for u in U:mask|=adj[u]
            assert all(mask&V for V in hypers), (q,m,c,U)
        if c==1 and (p,m)==(2,2):
            assert not (adj[ix[1]]&(flags[ix[0]]|flags[ix[1]]))
        if c==1 and (p,m)==(2,4):
            E0=[x for x in E if pow_(x,4)==x]
            assert len(E0)==4
            U=[x for x in E0 if x][:2]
            mask=adj[ix[U[0]]]|adj[ix[U[1]]]
            assert not (mask & sum(flags[ix[y]] for y in E0))
    tot=N*len(lines)*len(hypers)
    print(f"q={q}, m={m}, lines={len(lines)}, hyperplanes={len(hypers)}, fixtures={tot}",flush=True)
    return tot

if __name__=="__main__":
    print("total:",sum(check(p,m) for p,m in ((2,2),(2,3),(2,4),(3,2),(3,3),(5,2))))
