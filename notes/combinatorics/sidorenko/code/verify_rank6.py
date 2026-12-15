"""Exact rational arithmetic for the rank-six scalar contradiction."""
from fractions import Fraction as Q

SCALE = 10**6


def cube_bounds(value: Q) -> tuple[Q, Q]:
    if value < 0:
        raise ValueError(value)
    lo, hi = 0, 2 * SCALE
    v = value.numerator * SCALE**3 // value.denominator
    while hi**3 <= v:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 <= v:
            lo = mid
        else:
            hi = mid
    lower, upper = Q(lo, SCALE), Q(hi, SCALE)
    if not lower**3 <= value < upper**3:
        raise ArithmeticError(value)
    return lower, upper


def ceil_grid(value: Q) -> Q:
    return Q(-(-value.numerator * SCALE // value.denominator), SCALE)


def bounds(a: Q, b: Q, p: Q) -> tuple[Q, Q, Q]:
    """Return a lower bound on A and upper bounds on u,n."""
    if 20*p**3 >= 1+a:
        q = cube_bounds((1+a)/20)[0]
        A, U = 1 + 20*q**4, 1 - 20*q**5
    else:
        q = cube_bounds((1+a-5*p**3)/15)[0]
        A, U = 1 + 5*p**4 + 15*q**4, 1 - 5*p**5 - 15*q**5
    D = b/A
    if U <= 0:
        return A, U, Q(0)
    y = U*D**5
    if not 0 <= y < 1:
        raise ArithmeticError((a,b,p,y))
    N = ceil_grid(D * (1 + y/(5*(1-y))))
    return A, U, N


def excluded(a: Q, b: Q, t: Q, v: Q) -> bool:
    N = Q(17,20)
    L = 5*t**4
    for _ in range(2):
        A, U, N1 = bounds(a,b,v*(1+v*N))
        N = min(N,N1)
        if U <= 0 or L > U*N/5:
            return True
    B = b + 3*U*N**2/5
    C = cube_bounds(B)[1]
    X = 5*v**4*N**4
    F = -6 - 12*N + 9*v**2*N**2 + Q(604,81)*N*C
    R = (8 + 12*N + 12*X)*U*N/5 + F*(L if F <= 0 else 5*v**4) + B*C
    return A > R


def cover(a: Q, b: Q, t: Q, v: Q, depth: int = 0) -> int:
    if excluded(a,b,t,v):
        return 1
    if depth >= 12:
        raise ArithmeticError((a,b,t,v))
    s, h = (a+b)/2, (t+v)/2
    return sum(cover(i,j,k,l,depth+1) for i,j in [(a,s),(s,b)]
               for k,l in [(t,h),(h,v)])


def main() -> None:
    if not Q(332,100)**5 > 20**2:
        raise ArithmeticError
    for i in range(232):
        a, b = Q(i,100), Q(i+1,100)
        A, U, N = bounds(a,b,Q(1))
        if U <= 0:
            continue
        if not (N <= Q(17,20) and U*N**5/5 <= Q(1,64) and U*N/25 <= Q(7,20)**4):
            raise ArithmeticError((i,A,U,N))
    leaves = sum(cover(Q(i,10),Q(i+1,10),Q(j,20),Q(j+1,20))
                 for i in range(24) for j in range(7))
    print(f"Verified 232 preliminary intervals and {leaves} terminal rectangles.")


if __name__ == "__main__":
    main()
