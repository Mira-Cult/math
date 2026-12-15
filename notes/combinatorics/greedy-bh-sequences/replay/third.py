"""Check the polynomial comparisons in THIRD.md by exact interpolation."""

from fractions import Fraction as Q


def powers(values):
    """Coefficients from values at 0,1,... by the Newton forward formula."""
    result = [Q(0)] * len(values)
    basis = [Q(1)]  # binom(x, i)
    for i in range(len(values)):
        for j, term in enumerate(basis):
            result[j] += term * values[0]
        values = [b - a for a, b in zip(values, values[1:])]
        basis = [(a - i*b)/(i+1) for a, b in
                 zip([Q(0)] + basis, basis + [Q(0)])]
    return result


def gap(t, s, index):
    """Right minus left in (9), times (1+t)(2+t)."""
    q = 1 - t*s
    v = s/6 + t*s*s/12
    V = (1-t)*(1+2*s)/(2+t)
    W = (1-3*t)*(1+2*s)/(2+t)
    R = 1 + t*(1+s)/(3*(1+t))
    D = (1-2*t*t)*q*q
    A = [Q(7, 6)*((1-q)**2 + 5*t*q*(1-q) + 2*t*t*q*q),
         Q(35, 24)*(1-D) - R/4, R - 4*D/3][index]
    score = (1+t)/4 * Q(1123, 1000)*(1 + (V-1)/24)
    score += (1-t)/4*(A + (R-A)*W/4)
    return (1+t)*(2+t)*((1 + v + v*v/2)/3 - score)


def rectangle(index, j):
    """After substitution the degrees are at most 8 and 4."""
    rows = []
    for x in range(9):
        t = Q(x, 9*(1+x))
        rows.append(powers([gap(t, j+Q(2*y, 1+y), index)
                            * (1+x)**8 * (1+y)**4 for y in range(5)]))
    return min(min(powers(col)) for col in zip(*rows))


def small_gap(h, q):
    d, m = 2*h-1, h-1
    a, b, bound = {3: (5, 77, 1105), 4: (8, 64, 1171)}[h]
    V = (d-1)*(1 - 2*d*q/(2*d+1))
    prob = 1 - (1-Q(a, 100))*q**(2*m) - Q(b, 100)*(2*m)*(1-q)*q**(2*m-1)
    score = Q(d+1, 4*d)*Q(1105, 1000)*(1 + (V-1)/28)
    score += Q(h-2, 2*d)*Q(bound, 1000)*prob
    return Q(1, 3) - (1 - d*(1-q)/7)*score


def interval(h, j):
    d = 2*h-1
    return min(powers([small_gap(h, (j+Q(x, 1+x))/2)*(1+x)**d
                       for x in range(d+1)]))


if __name__ == "__main__":
    full = [[1000*rectangle(i, j) // 1 for j in (0, 2)] for i in range(3)]
    small = [[1000*interval(h, j) // 1 for j in (0, 1)] for h in (3, 4)]
    if full != [[11, 16], [31, 31], [34, 32]] or small != [[58, 3], [85, 11]]:
        raise ValueError((full, small))
    print(full, small)
