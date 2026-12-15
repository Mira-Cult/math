"""Rational contour quadrature for oscillatory tails."""
from fractions import Fraction as Q
from math import factorial
from functools import lru_cache
from lattice_bound import I, estimates, pi, sqrt


class C:
    def __init__(self,x,y=0):
        self.x,self.y = Q(x),Q(y)
    def __add__(self,b):
        return C(self.x+b.x,self.y+b.y)
    def __mul__(self,b):
        if isinstance(b,C):
            return C(self.x*b.x-self.y*b.y,self.x*b.y+self.y*b.x)
        return C(self.x*b,self.y*b)
    def __neg__(self):
        return C(-self.x,-self.y)
    def __sub__(self,b):
        return self+(-b)
    def inv(self):
        d = self.x**2+self.y**2
        return C(self.x/d,-self.y/d)


i = C(0,1)
zero = C(0)
DEGREE = 18
N = 48
SCALE = 10**15


def panel(r,t):
    # z = r+i(t+x), complex-x rational function. Expand (1-iz)/(1+iz)
    # times 1/(z-1)^2 - 1/(z+1)^2.
    z = C(r,t)
    a,b = (z-C(1)).inv(),(z+C(1)).inv()
    c = (C(1)+i*z).inv()
    # Equivalently partial fractions at z=1,-1,i (2,2,1).
    # (1-iz)/(1+iz)=2/(1+iz)-1. At 1, value -i and derivative -1.
    # At -1, value i and derivative 1. Residue of product at i is 2.
    va,vb,vc = a,b,c
    raw=[]
    for k in range(DEGREE+1):
        coef=vc*i*2-va-vb-i*(va*a+vb*b)*(k+1)
        raw.append(coef)
        va,vb,vc=-i*a*va,-i*b*vb,c*vc
    v = C(0)
    for k in range(0,DEGREE+1,2):
        s=sum((raw[j]*Q((-1)**(k-j),factorial(k-j)) for j in range(k+1)),zero)
        v+=s*Q(2,(k+1)*4**(k+1))
    return i*(C(1)+i*r)*(C(1)-i*r).inv()*v


@lru_cache(None)
def tail(r):
    f=sum(Q((-1)**j,4**j*factorial(j)) for j in range(14))
    if Q(1,4**14*factorial(14)) >= Q(1,SCALE):
        raise ArithmeticError("exponential error")
    x=y=Q(0)
    for j in range(N):
        w=panel(r,Q(2*j+1,4))
        t=Q(f**(2*j+1)*SCALE//1,SCALE)
        x+=Q(w.x*t*SCALE//1,SCALE)
        y+=Q(w.y*t*SCALE//1,SCALE)
    return x,y


def tail_box(r):
    x,y = tail(r)
    tol = Q(2,10**9)
    return I(x-tol,x+tol), I(y-tol,y+tol)


def need(t):
    return (3*t**4+2*t**3+8*t**2-2*t+1)/(2*t*(t*t-1)**2)


def check_tail_ratios():
    nodes = list(map(Q,['3','3.1','3.25','3.5','3.9','4.6','5.8','8']))
    limits = list(map(Q,['.96','.91','.838','.746','.629','.499','.364']))
    for a,b,limit in zip(nodes[:-1],nodes[1:],limits,strict=True):
        x,y = tail_box(b)
        if not need(a) < limit < (x/y).lo:
            raise AssertionError((a,b,limit))
        print('ratio at',b,'>',limit,'>',need(a))


def check_bounds():
    t = Q('3.17')
    gamma = (1+t*t)/2
    x,y = tail_box(t)
    K = sqrt(x*x+y*y)
    K.check('.11322447','.11322449')
    cases = [
        ((Q(1),Q('.5232'),Q('.52558')),
         [('.71577','.71578'),('-.22066','-.22065'),
          ('.736808','.736809'),('-.000052','-.000051')]),
        ((Q(100,101),Q('.52549'),Q('.52633')),
         [('.71736','.71738'),('-.22150','-.22149'),
          ('.735754','.735756'),('-.000015','-.000013')]),
    ]
    for (rho,a,v), limits in cases:
        ai,ao,p,b,K0,J0,D = estimates(rho,gamma,a,v)
        J = J0+rho*(K-K0)/pi
        ai.check('.508','.509')
        ao.check('1.2','1.26')
        for val, bounds in zip((p,b,J,D),limits,strict=True):
            val.check(*bounds)


check_tail_ratios()
check_bounds()
