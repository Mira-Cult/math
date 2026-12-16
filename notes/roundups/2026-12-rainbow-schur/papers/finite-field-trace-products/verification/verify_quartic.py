"""Direct quartic trace-product controls. Does not use quadratic tower formula."""
from itertools import product

def field(p,h):
    n=4*h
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
    ds=list(map(digits,seq))
    ts=[]
    for i in range(N):
        ti=enc([sum(v)%p for v in zip(*(ds[(i*q**j)%N] for j in range(4)))])
        ts.append(ti)
    k=sorted(set(ts))
    assert len(k)==q
    ids={a:i for i,a in enumerate(k)}
    assert all(ts.count(a)==q**3-(a==0) for a in k)
    # For c=X^j, enumerate every x=X^i and y=X^(j-i).
    # Directly test every pair of trace labels, counting all representations.
    g=[ids[x] for x in ts]
    hq=[q*a for a in g]
    lo=N
    r=g[::-1]
    for j in range(N):
        row=[0]*(q*q)
        ys=r[N-1-j:]+r[:N-1-j]
        for a,b in zip(hq,ys):
            row[a+b]+=1
        lo=min(lo,min(row))
        assert all(row), (q,j,row)
    print(f"q={q} modulus-low={f}, tested={N*q*q}, least count={lo}",flush=True)
    return N*q*q

def main():
    out=sum(test(p,h) for p,h in ((2,1),(3,1),(2,2),(5,1),(7,1),(2,3),(3,2)))
    print("total nonzero-target trace fixtures:",out)
if __name__=="__main__":main()
