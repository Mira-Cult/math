"""Construct exact integer phase-chain direction certificates for U_6,U_7,U_8."""
from collections import Counter, defaultdict
from itertools import combinations
from math import lcm


def labels(S,n):
    return [i for i in range(n) if (S>>i)&1]


def children(n):
    allset=(1<<n)-1
    out=defaultdict(list)
    omitted=lambda i:allset^(1<<i)
    out[allset]=[omitted(0),omitted(1)]
    for i in range(n):
        out[omitted(i)]=[omitted(i)^(1<<((i+d)%n)) for d in (1,2)]
    for k in range(1,n-2):
        occupied={}
        def assign(S,seen):
            for j in range(n):
                if (S>>j)&1:continue
                P=S|(1<<j)
                for slot in range(2):
                    key=(P,slot)
                    if key in seen:continue
                    seen.add(key)
                    if key not in occupied or assign(occupied[key],seen):
                        occupied[key]=S
                        return True
            return False
        for R in combinations(range(n),k):
            assert assign(sum(1<<i for i in R),set())
        for (P,_),S in occupied.items():out[P].append(S)
    assert all(len(x)<=2 and all((S & P)==S and (S^P).bit_count()==1 for S in x)
               for P,x in out.items())
    assert sum(map(len,out.values()))==len({S for x in out.values() for S in x})
    return out


def partition_group(rows,frequency,p):
    for t in rows:
        cut=frequency*t % p
        a=[];b=[];zeros=[]
        for x in rows:
            v=(frequency*x-cut)%p
            if not v:zeros.append(x)
            elif 2*v<p:a.append(x)
            else:b.append(x)
        if len(a)==len(b) and zeros==[t]:return a,b,t
    raise AssertionError("balanced split missing")


def create(n):
    m=n-2;full=(1<<n)-1
    q=lambda k:2**(k+1)-1
    Q=lcm(*(q(k) for k in (m,m+1,n)))
    C=children(n)
    parents={S:P for P,z in C.items() for S in z}
    roots=sorted(set(range(1,full+1))-parents.keys())
    chains={};phase={};seen={};active=Counter();stops={};freqs={}
    def tree(root):
        b=root.bit_count();p=q(b);col={x:i for i,x in enumerate(labels(root,n))}
        freqs[root]=col
        def go(R,S,free,prefix,constraints):
            assert set(col[i] for i in labels(S,n)).isdisjoint(constraints)
            assert len(constraints)+S.bit_count()==b
            assert free not in constraints and all(col[i]!=free for i in labels(S,n))
            assert len(R)==q(S.bit_count())
            path=prefix+(S,)
            active[S]+=len(R)
            for t in R:chains[root,t]=path
            childs=C[S]
            if childs:
                L,H,t=partition_group(R,2**free,p)
                if S.bit_count()>m:
                    assert len(childs)==2
                    stops[S]=(root,t)
                for V,Z in zip(childs,(L,H)):
                    go(Z,V,col[(S^V).bit_length()-1],path,constraints|{free})
        go(list(range(p)),root,b,(),set())
        for t in range(p):
            phase[root,t]=tuple((t*(2**col[i])*(Q//p))%Q if i in col else None for i in range(n))
    for R in roots:tree(R)
    assert set(active)==set(range(1,full+1))
    assert all(active[S]==q(S.bit_count()) for S in active)
    original=phase.copy()
    def omitted(*x):
        return full^sum(1<<i for i in x)
    requests=[(full,omitted(2,5)),(omitted(0),omitted(0,3)),(omitted(1),omitted(1,4))]
    requests.extend((omitted(i),omitted(i,(i+3)%n)) for i in range(2,n))
    assert len({r for _,r in requests[:3]})==3
    used=Counter();matches=[];merges={}
    def rotate_tree(root,delta):
        assert root not in seen
        seen[root]=True
        for t in range(q(root.bit_count())):
            phase[root,t]=tuple((v+delta[i])%Q if v is not None else None for i,v in enumerate(phase[root,t]))
    for t,(S,R) in enumerate(requests):
        assert R in roots and R.bit_count()==m and S&R==R
        src=stops[S];dst=(R,used[R]);used[R]+=1
        to_rot,other=(dst,src) if t<3 else (src,dst)
        delta=[0]*n
        for i in labels(R,n):delta[i]=(phase[other][i]-phase[to_rot][i])%Q
        rotate_tree(to_rot[0],delta)
        assert all(phase[src][i]==phase[dst][i] for i in labels(R,n))
        matches.append((src,dst))
        merges[dst]=src
    assert max(used.values())<=3
    for root in roots:
        keys=[(root,t) for t in range(q(root.bit_count()))]
        for j in labels(root,n):
            assert len({(phase[k][j]-original[k][j])%Q for k in keys})==1
    removed={a for a,_ in matches}
    assert len(removed)==len(merges)==n+1
    directions=set()
    for k,Ss in chains.items():
        if k in removed:continue
        if k in merges:
            u=merges[k]
            T=chains[u]+Ss
            assert all((V&P)==V and V!=P for P,V in zip(T,T[1:]))
            z=phase[u]
            assert all(z[i]==phase[k][i] for i in labels(Ss[0],n))
            Ss=T
        else:z=phase[k]
        exponent=[None]*n
        for j in labels(Ss[-1],n):exponent[j]=0
        for i,(P,V) in enumerate(zip(Ss,Ss[1:])):
            for j in labels(P^V,n):exponent[j]=len(Ss)-1-i
        for i,S in enumerate(Ss):
            assert all(exponent[j] is not None and exponent[j]<=len(Ss)-1-i for j in labels(S,n))
            assert all(exponent[j] is None or exponent[j]>len(Ss)-1-i for j in labels(full^S,n))
        directions.add(tuple(None if e is None else (z[i],e) for i,e in enumerate(exponent)))
    assert len(directions)==n*(n-1)//2*q(m)
    return Q,len(roots),len(phase),len(removed),len(directions),len(active)


if __name__=="__main__":
    expect={6:465,7:1323,8:3556}
    for n,v in expect.items():
        Q,root_count,before,absorbed,after,supports=create(n)
        assert after==v
        print(f"n={n}: phase modulus={Q}; roots={root_count}; premerge={before}; absorbed={absorbed}; final={after}; supports={supports}")
