"""Exact Taylor and polygon controls for the fixed-oval asymptotic."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial


def mono(c,a=0,b=0,k=0,k1=0):
    return {(a,b,k,k1):Q(c)}


def add(*polys):
    out=defaultdict(Q)
    for p in polys:
        for x,y in p.items():out[x]+=y
    return {x:y for x,y in out.items() if y}


def scale(p,c):return {x:y*c for x,y in p.items() if y*c}


def mul(p,q):
    out=defaultdict(Q)
    for x,y in p.items():
        for u,v in q.items():
            t=tuple(a+b for a,b in zip(x,u))
            if sum(t[:2])<=5:out[t]+=y*v
    return {x:y for x,y in out.items() if y}


def expansion():
    # Chord components in the oriented normalized frame (u,v).
    x=add(mono(1,a=1),mono(Q(-1,6),a=3,k=1),mono(Q(1,24),a=4,k1=1))
    y=add(mono(Q(-1,2),a=2),mono(Q(1,24),a=4,k=1))
    z=add(mono(1,b=1),mono(Q(-1,6),b=3,k=1),mono(Q(-1,24),b=4,k1=1))
    w=add(mono(Q(1,2),b=2),mono(Q(-1,24),b=4,k=1))
    area=scale(add(mul(x,w),scale(mul(y,z),-1)),Q(1,2))
    leading=add(mono(Q(1,4),a=2,b=1),mono(Q(1,4),a=1,b=2))
    expected=mul(leading,add(mono(1),mono(Q(-1,12),a=2,k=1),
                             mono(Q(-1,12),a=1,b=1,k=1),mono(Q(-1,12),b=2,k=1)))
    assert area==expected
    # Identity check for the 1/4 correction in the circle series.
    mul1=lambda a,b:{i:sum(v*b.get(i-j,0) for j,v in a.items()) for i in range(10)}
    sin={i:Q((-1)**(i//2),factorial(i)) for i in (1,3,5,7,9)}
    onc={i:Q((-1)**(i//2+1),factorial(i)) for i in (2,4,6,8)}
    circ=mul1(sin,onc)
    assert [circ[i] for i in (3,5,7)]==[Q(1,2),Q(-1,8),Q(1,80)]
    print("exact bivariate ear jet degree<=5; exact circle coefficients 1/2, -1/8, 1/80")


def area2(u,v,w):
    return abs((v[0]-u[0])*(w[1]-u[1])-(v[1]-u[1])*(w[0]-u[0]))


def polygon_tests():
    # Increasing rational slopes, plus the point at infinity, give cyclic order.
    args=[Q(-5),Q(-2),Q(-1),Q(-1,2),Q(0),Q(1,3),Q(1),Q(2),Q(3),Q(6)]
    X=[((1-t*t)/(1+t*t),2*t/(1+t*t)) for t in args]+[(Q(-1),Q(0))]
    maps=[((1,0),(0,1)),((3,2),(1,4)),((Q(3,2),Q(-2,3)),(Q(1,5),Q(7,4)))]
    tests=0
    for (a,b),(c,d) in maps:
        det=a*d-b*c
        Y=[(a*x+b*y,c*x+d*y) for x,y in X]
        for k in range(3,len(X)+1):
            for choices in combinations(range(len(X)),k):
                P=[X[j] for j in choices];S=[Y[j] for j in choices]
                all_triangles=min(area2(*z) for z in combinations(P,3))
                ears=min(area2(P[i-1],P[i],P[(i+1)%k]) for i in range(k))
                im=min(area2(*z) for z in combinations(S,3))
                assert all_triangles==ears and im==det*ears
                tests+=1
    print(f"rational polygon and ellipse controls={tests}")


if __name__=="__main__":
    expansion()
    polygon_tests()
