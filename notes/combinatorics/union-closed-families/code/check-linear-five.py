"""Exact rational certificates for four projected edges per root vertex."""

from fractions import Fraction as F
from itertools import product
from math import comb


def require(test):
    if not test:
        raise ArithmeticError("certificate failed")


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def linear_bound(q100, a, b):
    # q x^(71/100) y^(29/100) <= a x + b y
    require(a > 0 and b > 0)
    require(q100 <= (a / F(".71"))**71 * (b / F(".29"))**29)


def check_masks():
    u = F(".7643")
    masks = list(product((0, 1), repeat=3))
    weights = [u**sum(x) / comb(3, sum(x)) for x in masks]

    def average(f):
        return sum(p * f(x) for x, p in zip(masks, weights)) / sum(weights)

    def q(x, i):
        if i == 3:
            return F(3, 4)**4
        return F(3, 4)**3 * (1 - F(x[i], 2))

    for i in range(4):
        require(average(lambda x: q(x, i)) <= F(".34"))
        for j in range(4):
            r = average(lambda x: 1 - (1 - q(x, i)) * (1 - q(x, j)))
            require(r <= F(".5605"))


def count_indices(n):
    return [(a, b) for a in range(n+1) for b in range(n+1-a)]


def component(s, row, label, r=None):
    # Type 0 is a pair. Type 1 is a singleton.
    k, i, a = map(int, label[1:])
    h, j = row[k]
    z, w = row[1-k]
    m = (4-s, s)[k]
    n = 4-m
    if label[0] == "D":
        require(a >= 1 and i+a <= m)
        return (h == i) * (a * (j == a) - (m-i-a+1) * (j == a-1))
    require(1 <= i <= m and a <= n)
    if label[0] == "S":
        cap = 3*i-j if k == 0 else i
        return (z+w == a) * ((m-i+1) * (h+j == i-1) - cap * (h+j == i))
    require(label[0] == "R")
    if r is None:
        r = (F(".5605"), F(".34"))[k]
    return choose(n-w, a-w) * (
        (1-r) * j * choose(m-j, i-j) - r * h * choose(m-j-1, i-j-1)
    )


A = (F(".1734"), F(".1414"), F(".1153"))
H = (F(".173"), F(".141"), F(".115"))
SHIFT = F(".0175")


def loss(s, t):
    return F(".2357") - F(".019") * (s+t)


# Entries in millionths. Each triple gives label, full and restricted weights.
CROSS = {
    (0, 0): (235573, 40, """
        D011 11719 22500 D012 0 1950 D021 0 32456 D022 0 2544
        D031 0 40643 R010 94942 23679 R020 14909 14909 R030 4626 4626
        R040 15041 15041 S010 112157 20050 S020 29382 4942 S030 10499 1405
    """),
    (0, 1): (263878, 5881, """
        D011 0 31955 D012 0 13443 D021 0 39764 D022 0 7809
        D031 0 18440 R010 120923 58518 R020 2500 2500 R040 25437 25437
        S010 124041 21840 S020 31975 5048 S030 11687 3647 S040 1457 0
    """),
    (0, 2): (293549, 8490, """
        D011 0 22135 D012 0 3367 D021 27784 26900 D022 0 126
        D031 0 26271 R010 44752 22296 R020 14807 14807 R040 17427 17427
        S010 133300 22938 S020 36050 5981 S030 19934 2321 S040 9375 0
    """),
    (1, 0): (152934, 40, """
        D011 38048 14879 D012 0 3720 D021 0 22318 R011 39291 13273
        R021 37937 6636 R031 13273 13273 R110 309900 127960 S010 96433 0
        S020 20780 0 S021 7771 0 S030 1309 0 S110 215968 61200
        S111 83424 0 S112 25363 0
    """),
    (1, 1): (171255, 40, """
        D011 21651 13817 D012 0 3720 D021 0 21256 R011 68666 15688
        R021 21239 6636 R031 13273 13273 R110 271900 134114 S010 104179 1062
        S011 11733 0 S020 26653 0 S021 4823 0 S030 5719 0
        S110 244408 71015 S111 70616 1062 S112 40801 0
    """),
    (1, 2): (188990, 40, """
        D002 0 3249 D003 0 4289 D011 3590 5343 D012 0 2089
        D021 0 13004 R011 88772 23323 R021 13882 13882 R031 3515 3515
        R110 233900 165624 S010 106671 0 S011 27145 0 S020 31310 0
        S021 2253 0 S030 8687 0 S110 283298 81200 S111 50470 0
        S112 53769 0
    """),
    (2, 0): (99827, 40, """
        D002 0 4904 D011 27899 0 R012 53696 42227 R022 48170 8750
        R110 148950 65435 R120 98307 98307 S010 67424 0 S020 11402 0
        S021 3328 0 S110 204713 21100 S111 47124 0 S112 13458 0
        S120 57096 0 S121 14599 0
    """),
    (2, 1): (115801, 40, """
        D001 0 998 D002 0 5343 D011 11862 0 R012 68632 41952
        R022 32719 7752 R110 129950 69353 R120 85767 85767 S010 99568 0
        S020 19358 0 S110 199581 28598 S111 67417 0 S112 29161 0
        S120 56807 0 S121 22472 0
    """),
    (2, 2): (131537, 40, """
        D001 0 4624 D002 0 6937 R011 13256 0 R012 47237 40954
        R022 26872 4126 R110 110950 73228 R120 61575 61575 R121 5826 0
        S010 121279 0 S011 3980 0 S020 24963 0 S110 202053 35724
        S111 78617 0 S112 39757 0 S120 56398 0 S121 28199 0
    """),
}


def check_cross():
    tests = 0
    for s, t in product(range(3), repeat=2):
        q100 = F(3, 4)**(100*(4-s)) * F(1, 2)**(71*s)
        linear_bound(q100, A[s], H[s])
        b = loss(s, t)
        cap, error, text = CROSS[s, t]
        require(error >= 0)
        require(cap + CROSS[t, s][0] <= 2_000_000 * b)
        terms = text.split()
        require(len(terms) % 3 == 0)
        coeffs = []
        for key, x, y in zip(terms[::3], terms[1::3], terms[2::3]):
            x, y = int(x), int(y)
            require(min(x, y) >= 0)
            if key[0] == "R":
                require(x >= y)
            coeffs.append((key, x, y))
        for row in product(count_indices(4-s), count_indices(s)):
            u = sum(map(sum, row)) == 0
            d = row[0][1] + row[1][1] == 0
            full = A[s] + (1-A[t])*u - (2*b-H[s]+SHIFT)*d
            rest = SHIFT + (2*b-H[t])*u - b*d
            f, g = cap-error, error
            for key, x, y in coeffs:
                v = component(s, row, key)
                f += x*v
                g += y*v
            require(1_000_000 * full <= f and 1_000_000 * rest <= g)
            tests += 2
    return tests


# (endpoint, restriction, coefficient of B, constant, multiplier) in 1/100000.
TRADES = {
    (0, 0): [(0, 0, 10752, 21058, 12809), (0, 1, 9176, 22465, 81900),
             (1, 0, 10752, 21058, 62731), (1, 1, 9176, 22465, 16723)],
    (1, 0): [(0, 0, 14335, 28077, 60713), (0, 1, 12235, 29954, 22960),
             (1, 0, 13188, 19372, 15290), (1, 1, 10299, 21431, 76183)],
    (1, 1): [(0, 0, 16612, 26436, 30279), (0, 1, 13731, 28575, 3438),
             (0, 1, 13185, 29052, 53778), (1, 0, 16612, 26436, 39631),
             (1, 1, 13731, 28575, 43763)],
    (2, 0): [(0, 0, 18308, 38099, 55647), (0, 0, 17580, 38736, 25831),
             (1, 1, 15010, 18375, 71377), (1, 1, 14028, 18889, 28623)],
    (2, 1): [(0, 0, 22149, 35248, 61782), (0, 1, 20010, 36741, 10159),
             (0, 1, 19113, 37435, 6105), (1, 0, 21568, 23762, 8984),
             (1, 1, 17584, 25829, 84998)],
    (2, 2): [(0, 0, 26685, 32665, 28810), (0, 1, 23445, 34439, 53976),
             (1, 0, 26685, 32665, 31006), (1, 1, 24939, 33581, 16794),
             (1, 1, 23445, 34439, 33611)],
}


def check_trades():
    tests = 0
    for h in range(3):
        for j in range(h+1):
            terms = TRADES[h, j]
            beta = F(".068") + (h+j) * (F(".032") if h < 2 else F(".041"))
            for v, flag, b, a, y in terms:
                require(v in (0, 1) and flag in (0, 1) and y >= 0)
                linear_bound(F(3, 4)**(100*(4-(h, j)[v])), F(a, 100000), F(b, 100000))
            for st in product(range(3), repeat=2):
                # 0 in D, 1 in B but not D, 2 outside B
                obj = (0 in st) - F(".35")
                dom = 1 + (st[0] < 2) + (st[1] < 2) - (st == (0, 0))
                rhs = beta * dom
                for v, flag, b, a, y in terms:
                    if flag == 0 or st[1-v] != 0:
                        rhs += F(y, 10**10) * (
                            100000 * (st[v] == 0) - b * (st[v] < 2) - a
                        )
                require(obj <= rhs)
                tests += 1
            if h == 0:
                require(1 - (1-F(3, 4)**4)**2 <= F(".533"))
            elif h == 1:
                r = 1-(1-F(3, 4)**(4-h))*(1-F(3, 4)**(4-j))
                require((r-F(".533"))*beta <= (r-F(".35"))*F(".032")*(h+j))
    return tests


# Rows D1,D2,D3, S1,S2,S3, R4, T1,T2,T3,T4 in millionths.
RESTORE = [
    (F(".5"), F(".0166"), F(".010"), [
        7423, 2146, 0, 138139, 33702, 12429, 43054, 116929, 45703, 0, 0]),
    (F(".531"), F(".005"), F(".011"), [
        12632, 9594, 0, 135584, 33799, 12713, 25700, 133058, 31332, 20238, 0]),
    (F(2, 3), F("-.045"), F(".016"), [
        42388, 45194, 706, 119886, 32160, 11561, 0, 139890, 23892, 46939, 19370]),
]


def check_restore():
    tests = 0
    for index, (g, c, e, y) in enumerate(RESTORE):
        require(min(y) >= 0)
        t = F(".041") if index == 2 else F(".032")
        require(index != 2 or y[6] == 0)
        require(t*(y[6] + sum(comb(3, i)*y[7+i] for i in range(4))) <= 10**6*e)
        for h, j in count_indices(4):
            row = ((h, j), (0, 0))
            labels = ["D011", "D021", "D031", "S010", "S020", "S030", "R040"]
            vals = [component(0, row, key, F(".533")) for key in labels]
            for a in range(1, 5):
                val = component(0, row, "R0"+str(a)+"0", F(".35"))
                vals.append(val-F(".068")*a*choose(4-j, a-j))
            target = (h+j == 0) - g*(j == 0) - c
            require(target*10**6 <= sum(a*v for a, v in zip(y, vals)))
            tests += 1
    return tests


def main():
    check_masks()
    print("Removal inequalities", check_cross())
    print("Pair inequalities", check_trades())
    print("Restoration inequalities", check_restore())
    require(F(".9834")*F(".531") <= F(".5")*F("1.045"))
    require((F(".010")*F(".995")+F(".011")*F(".9834")+F(".016"))/2 <= F(".019"))
    for n in (0, 16):
        z = 3 * F(".7643")**(4-n//4) * F(".8403")**(n//4)
        z *= F(".9834")*F(".995")-F(".019")*n
        require(z > F(5003, 4997))
    print("All checks passed")


if __name__ == "__main__":
    main()
