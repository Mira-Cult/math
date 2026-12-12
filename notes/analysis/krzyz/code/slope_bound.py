"""Elementary rational check for the two lines at the end of slope.md."""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import isqrt, comb, factorial
from functools import reduce

@dataclass(frozen=True)
class I:
    lo: Q
    hi: Q
    def __post_init__(self):
        if self.lo > self.hi:
            raise ValueError(self)
    def __neg__(self):
        return I(-self.hi,-self.lo)
    def __add__(self,b):
        b=iv(b)
        return I(self.lo+b.lo,self.hi+b.hi)
    __radd__=__add__
    def __sub__(self,b):
        return self+(-b)
    def __rsub__(self,b):
        return (-self)+b
    def __mul__(self,b):
        b=iv(b)
        v=[x*y for x in (self.lo,self.hi) for y in (b.lo,b.hi)]
        return I(min(v),max(v))
    __rmul__=__mul__
    def __truediv__(self,b):
        b=iv(b)
        if b.lo <= 0 <= b.hi:
            raise ZeroDivisionError()
        return self * I(1/b.hi,1/b.lo)
    def __rtruediv__(self,b):
        return iv(b)/self
    def __pow__(self,n):
        return reduce(lambda a,b:a*b,[self]*n,iv(1))
    def check(self,lo,hi):
        if not Q(lo) < self.lo <= self.hi < Q(hi):
            raise AssertionError((self, lo, hi))
        print(lo, '<', float(self.lo), float(self.hi), '<', hi)

def iv(x):
    return x if isinstance(x,I) else I(Q(x),Q(x))

def sqrt(x):
    x=iv(x)
    return I(Q(isqrt(int(x.lo*10**22)),10**11), Q(1+isqrt(int(x.hi*10**22)),10**11))

def asin(z):
    if not 0<=z.lo<=z.hi<1:
        raise ValueError(z)
    return (sum(Q(comb(2*k,k),(2*k+1)*4**k)*z**(2*k+1) for k in range(46))
            +I(Q(0),z.hi**93/(1-z.hi**2)))

def trig(z,j):
    if not 0 <= z.lo <= z.hi <= 1:
        raise ValueError(z)
    return (sum(Q((-1)**(k//2),factorial(k))*z**k for k in range(j,16,2))
            +I(-Q(1,factorial(16)),Q(1,factorial(16))))

pi=I(Q('3.14159265358'),Q('3.14159265360'))
e=I(Q('2.71828182845'),Q('2.71828182847'))

# Verify pi and e input enclosures independently.
def atan_bound(n):
    return sum(Q((-1)**k,(2*k+1)*n**(2*k+1)) for k in range(9)) + I(Q(-1,19*n**19),Q(0))

(16*atan_bound(5)-4*atan_bound(239)).check(pi.lo, pi.hi)
(sum(Q(1,factorial(k)) for k in range(15)) + I(Q(0),Q(2,factorial(15)))).check(e.lo,e.hi)

def X(a,t):
    return (t*asin(sqrt(a/t))+sqrt(a*(t-a)))*2/pi

def V(q):
    return ((q+2*sqrt(2))/sqrt(q*(q+4*sqrt(2)))-1)/2

def evaluate(rho,gamma,a):
    tau=Q(1,gamma-1)
    C=1/(2*sqrt(2)*(1-3/e**2))
    B=1/(2*sqrt(2))-2*C/e**2
    q=sqrt(2)*(sqrt(gamma)+1/sqrt(gamma)-2)
    F=sqrt(2*gamma**3)/(gamma-1)**3
    K=B*F+C*(tau-V(q+2))
    x=X(a,1)
    x=I(Q(int(x.lo*10**15),10**15),Q(1+int(x.hi*10**15),10**15))
    z=pi*(1-x)/rho
    u=1-2*(1-x)+(2+tau)*rho*trig(z,1)/pi+rho*K/pi-tau*(X(a,gamma)-x)
    d=(2+tau)*(1-trig(z,0))-tau*sqrt((gamma-a)/(1-a))
    return x,K,u,d

data=[
    ((Q(1),6,Q(1,2)),[('0.81830','0.81832'),('0.11185','0.11186'),('0.77939','0.77940'),('-0.315','-0.314')]),
    ((Q(16,25),5,Q(103,200)),[('0.82771','0.82772'),('0.15296','0.15298'),('0.73470','0.73471'),('-0.0025','-0.0024')])
]
for params,enclosures in data:
    for y,enclosure in zip(evaluate(*params),enclosures,strict=True):
        y.check(*enclosure)
