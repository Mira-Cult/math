"""Direct cubic trace-product controls. Does not use projective curves."""
from itertools import product

def field(p,h):
    n=3*h
    Q=p**n
    q=p**h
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

def test(p,h):
    q,f,seq,digits,enc=field(p,h)
    N=len(seq)
    logs={x:i for i,x in enumerate(seq)}
    Q=N+1
    vals=list(map(digits,range(Q)))
    def add(*xs):
        return enc([sum(s)%p for s in zip(*(vals[x] for x in xs))])
    def mul(x,y):
        return seq[(logs[x]+logs[y])%N] if x and y else 0
    def inv(x):
        return seq[-logs[x]%N]
    def power(x,e):
        return seq[(logs[x]*e)%N] if x else 0
    def neg(x):
        return enc([(-a)%p for a in vals[x]])
    def tr(x):
        return add(x,power(x,q),power(x,q*q))
    ts=[tr(x) for x in seq]
    k=sorted(set(ts))
    ids={a:i for i,a in enumerate(k)}
    assert len(k)==q
    assert all(ts.count(a)==q*q-(a==0) for a in k)
    kset=set(k)
    u=next(x for x in seq if not tr(x))
    v=next(x for x in seq if not tr(x) and mul(x,inv(u)) not in kset)
    alpha=mul(v,inv(u))
    alph2=mul(alpha,alpha)
    u2=mul(u,u)
    good=set()
    allc=set()
    for a,b,c in product(k,repeat=3):
        val=mul(u2,add(a,mul(b,alpha),mul(c,alph2)))
        assert val not in allc
        allc.add(val)
        if c==0 or any(add(a,mul(b,z),mul(c,mul(z,z)))==0 for z in k):
            good.add(val)
    assert len(allc)==Q and Q-len(good)==q*(q-1)**2//2
    xs=[q*ids[y] for y in ts]
    g=[ids[y] for y in ts]
    reverse=g[::-1]
    missing=0
    for j,c in enumerate(seq):
        row=[0]*(q*q)
        ys=reverse[N-1-j:]+reverse[:N-1-j]
        for a,b in zip(xs,ys):
            row[a+b]+=1
        for ia,a in enumerate(k):
            for ib,b in enumerate(k):
                expected=c in good if a==b==0 else not (p!=2 and a and b and mul(a,b)==c)
                assert bool(row[q*ia+ib])==expected,(q,c,a,b,row[q*ia+ib])
                missing+=not expected
    # Cross-check the stated explicit cubic isotope on a fixed grid.
    isotope=0
    if p!=2:
        half=inv(add(1,1))
        def U(x):return add(tr(x),neg(x))
        def A(x):return add(mul(half,tr(x)),neg(x))
        for x,y in product([0]+seq[:min(30,N)],repeat=2):
            a,b=A(x),A(y)
            B=add(mul(a,b),neg(mul(tr(a),tr(b))))
            D=add(mul(power(x,q),power(y,q*q)),mul(power(x,q*q),power(y,q)))
            assert B==neg(mul(half,U(D)))
            isotope+=1
    print(f"q={q}, tested={N*q*q}, omitted={missing}, isotopy={isotope}; modulus-low={f}",flush=True)
    return N*q*q,missing,isotope

def main():
    rows=[test(p,h) for p,h in ((2,1),(3,1),(2,2),(5,1),(7,1),(2,3),(3,2),(11,1),(2,4))]
    print("totals nonzero-target trace fixtures/omitted/isotopy:",*[sum(r[i] for r in rows) for i in range(3)])
if __name__=="__main__":main()
