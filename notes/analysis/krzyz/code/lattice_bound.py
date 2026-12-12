"""Check the rational enclosures of lattice.md, with Simpson remainder."""
from slope_bound import I, Q, X, iv, pi, sqrt, trig

N = 256
SCALE = 10**15


def atan_small(x):
    """Alternating series for |x|<=0.54, rounded outward term by term."""
    if abs(x)>Q(54,100):
        raise ValueError(x)
    a,b = x.numerator,x.denominator
    h,k = a,b
    lower = 0
    for j in range(29):
        lower += (SCALE*h)//((2*j+1)*k)
        h,k = -h*a*a,k*b*b
    # Remainder at most 0.54^59 / 59 < 10^-15.
    return I(Q(lower-1,SCALE),Q(lower+30,SCALE))


def atan(t):
    if t<Q(1,2):
        return atan_small(t)
    return pi/4+atan_small((t-1)/(t+1))


def phase(t):
    t = iv(t)
    return t+pi/2-1-2*I(atan(t.lo).lo,atan(t.hi).hi)


def moments(lower,upper,gamma,v0,inner):
    # Integrals of W(t)*(v0-Q(t))^k, 1<=k<=4.
    step = (upper-lower)/(2*N)
    sums = [iv(0) for _ in range(5)]
    for j in range(2*N+1):
        t = lower+j*step
        z = v0-phase(t)
        if inner:
            w = 2*t*t/(1+t*t)
        else:
            w = (2-(t*t-1)/(gamma-1))/(1+t*t)
        weight = 1 if j==0 or j==2*N else 2+2*(j%2)
        term = weight*w
        for k in range(1,5):
            term *= z
            sums[k] += term
    err = N*210*Q(16,15)*step.hi**5
    return [x*step/3+I(-err,err) for x in sums]


def tail(gamma):
    t = sqrt(2)*(sqrt(gamma)+1/sqrt(gamma)-2)
    def F(q):
        v = q*(q+4*sqrt(2))
        return 4/v/sqrt(v)
    return sum(Q(c,1000)*F(t+Q(21*j,50)) for j,c in
               enumerate([156,685,-1135,3580,-2262]))


def estimates(rho,gamma,a0,v0):
    tau = Q(1,gamma-1)
    t0,t1 = iv(Q(1,16)),sqrt(2*gamma-1)
    ai,ao = phase(t0),phase(t1)
    inside = moments(t0,iv(1),gamma,v0,True)
    outside = moments(iv(1),t1,gamma,v0,False)
    m = [u+v for u,v in zip(inside,outside,strict=True)]
    H = (2+tau)*(v0-trig(iv(v0),1))+m[2]/2-m[4]/24
    p = (2+tau)*(1-trig(iv(v0),0))+m[1]-m[3]/6
    b = H-p*v0
    K = tail(gamma)
    J = 1+tau-tau*X(a0,gamma)-p*(1-X(a0,1))+rho*(K-b)/pi
    D = p-tau*sqrt((gamma-a0)/(1-a0))
    return ai,ao,p,b,K,J,D


cases = [
    ((Q(1),Q('5.8'),Q('.52745'),Q('.5177')),
     [('.508','.509'),('1.27','1.31'),('.69581','.69582'),
      ('-.20947','-.20946'),('.11193','.11194'),('.73922','.73923'),
      ('-.00009','-.00008')]),
    ((Q(29,30),Q('5.6'),Q('.53235'),Q('.5259')),
     [('.508','.509'),('1.20','1.26'),('.71561','.71562'),
      ('-.22038','-.22037'),('.11864','.11865'),('.73573','.73574'),
      ('-.00002','-.00001')]),
]

for params, intervals in cases:
    for val, limits in zip(estimates(*params), intervals, strict=True):
        val.check(*limits)
