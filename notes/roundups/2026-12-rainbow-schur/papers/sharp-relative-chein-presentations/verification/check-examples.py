"""Finite controls for §§2, 4–6, independent of the manuscript proofs."""
from itertools import product

# Chein rank-two example; evaluate actual group operations in the affine test.
mul=lambda x,y:((x[0]+(-1)**x[1]*y[0])%3,x[1]^y[1])
sq=lambda x:mul(x,x)
sand=lambda x,y: mul(mul(x,y),x)
unit=(0,0);s=(0,1)
for eps in [0,1]:
    all_ok=[]; pairs=[0,0,0]; sqok=0
    for a,X,Y in product(range(3),repeat=3):
        u=(a,eps);r=(X,0);h=(Y,0);c=mul(s,u);t=mul(r,s)
        tests=[sq(mul(r,u))==mul(sq(c),sq(u)),sq(mul(t,u))==sq(u),mul(sand(u,h),sand(c,h))==((-2*Y)%3,0)]
        if eps==1: assert tests==[(-2*a)%3==0,2*(X-a)%3==0,(-2*a+2*Y)%3==0]
        sqok+=(sq(u)==unit)
        for j in range(3): pairs[j]+=int(all(tests[:j]+tests[j+1:]))
        if all(tests): all_ok.append((a,X,Y))
    assert all_ok==[(0,0,0)] and pairs==[3,3,3]
    print('27 tests, epsilon=%d:'%eps,'all',len(all_ok),'pairs',pairs,'u^2=1',sqok)
# In the same affine group, two distinct reflections realize the two transpositions.
# Boundaries: test the pair at even m against the S3 countermodel.
u=s;r=t=(1,1)
assert sq(r)==sq(u)==unit and mul(r,u)!=unit
assert sq(mul(r,u))==mul(sq(mul(t,u)),sq(u)) and sq(mul(mul(r,t),u))==sq(u)
assert sq(mul(r,u))!=unit
print('even-m countermodel: both original mixed equations true, (ru)^2 !=1')
# Cyclic bit obstruction: every labelled trilinear contribution.
def f(x,y,p):
    i,j,l=x;I,J,L=y;a,b,c,e=p
    return (i*(a*I+b*J+c*L)+e*(i*j*L+i*l*J+j*l*I))%2
add=lambda x,y: tuple(a^b for a,b in zip(x,y))
bits=list(product(range(2),repeat=3))
menus=set()
for p in product(range(2),repeat=4):
    menus.add(tuple(f(x,x,p) for x in bits if x[0]))
    for x,y,z in product(bits,repeat=3):
        assert f(x,y,p)^f(z,x,p)^f(add(x,y),add(z,x),p)==f(y,z,p)^f(add(y,z),x,p)^f(x,add(add(y,z),x),p)
assert len(menus)==16
print('cyclic bits: 8,192 Moufang tests; 16 distinct square menus')