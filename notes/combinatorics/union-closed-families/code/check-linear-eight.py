"""Exact count inequalities for linear triples with two or three other pairs."""
from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product
from math import factorial

UNIT = 10**6
MASK = {"N": {0, 1, 2}, "D": {0}, "O": {1}, "W": {0, 1}, "A": {1, 2}}


TABLE_2 = [
    [
        (437457, -562543, -402543),
        (436364, -563636, -383636),
        (432523, -567477, -367477),
        (426554, -573446, -353446),
        (418895, -581105, -341105),
        (409867, -590133, -330133),
        (399710, -600290, -320290),
        (388610, -611390, -311390),
    ],
    [
        ((-454586, -2, 442287), []),
        ((-435418, -24894, 446503), [('D', 7, 28536), ('A', 7, 79938)]),
        ((-420812, -54787, 445213), [('D', 7, 62805), ('A', 7, 175934)]),
        ((-405755, -84621, 443447), [('D', 7, 97006), ('A', 7, 271743)]),
        ((-358043, -173451, 435310), [('D', 7, 198842), ('A', 7, 557014)]),
        ((-289148, -289148, 417959), [('D', 7, 331477), ('A', 7, 928565)]),
        ((-252768, -345262, 406578), [('D', 7, 395807), ('A', 7, 1108770)]),
        ((-215306, -399898, 393455), [('D', 7, 458441), ('A', 7, 1284226)]),
        ((-177401, -453301, 378169), [('D', 7, 516646), ('A', 4, 76945), ('A', 5, 1293575)]),
        ((-142584, -508609, 357416), [('D', 7, 552834), ('A', 2, 1093341), ('A', 3, 302250)]),
        ((-76714, -617911, 305969), [('D', 5, 264691), ('D', 6, 302151), ('A', 2, 1485889)]),
        ((-49101, -674592, 272338), [('D', 1, 231021), ('D', 2, 283066), ('A', 0, 1461017)]),
        ((194607, -1111956, -188076), [('D', 0, 14939), ('O', 0, 895193), ('A', 0, 43626)]),
    ],
    [
        (1012675, [
            (('D', 'NN', 'NN'), 10, 1386187),
            (('D', 'NW', 'NN'), 11, 2572841),
            (('D', 'NW', 'NW'), 11, 160513),
            (('D', 'WW', 'NN'), 11, 1146630),
            (('D', 'WW', 'WW'), 12, 1590536),
            (('D', 'OO', 'NN'), 1, 2162828),
            (('D', 'AA', 'NA'), 8, 230409),
            (('D', 'NN+', 'AA'), 8, 58651),
            (('D', 'NN+', 'NN+'), 9, 4904852),
            (('D', 'WW+', 'NA'), 1, 4036881),
            (('D', 'WW+', 'OO'), 8, 62701),
            (('D', 'WW+', 'NN+'), 3, 850746),
            (('D', 'WW+', 'NN+'), 5, 579197),
            (('O', 'NW', 'NN'), 8, 607089),
            (('O', 'NW', 'NW'), 8, 193107),
            (('O', 'WW', 'NN'), 8, 1776288),
            (('O', 'WW', 'NW'), 8, 145344),
            (('O', 'WW', 'NA'), 1, 177854),
            (('O', 'WW', 'WW'), 8, 430448),
            (('O', 'WA', 'NN'), 7, 718690),
            (('O', 'OO', 'NN'), 7, 309716),
            (('O', 'OO', 'NO'), 1, 151033),
            (('O', 'OO', 'WW'), 1, 131014),
            (('O', 'OO', 'WO'), 1, 3487),
            (('O', 'OO', 'OO'), 0, 8633),
            (('O', 'AA', 'NW'), 1, 2617),
            (('O', 'AA', 'NA'), 7, 16806),
            (('O', 'AA', 'AA'), 7, 61245),
            (('O', 'NN+', 'NN'), 1, 653622),
            (('O', 'NN+', 'NW'), 1, 76319),
            (('O', 'NN+', 'WW'), 1, 1398179),
            (('O', 'NN+', 'OA'), 7, 56711),
            (('O', 'NN+', 'NN+'), 5, 123214),
            (('O', 'NN+', 'NN+'), 7, 4039422),
            (('O', 'NW+', 'NA'), 6, 131211),
            (('O', 'NW+', 'AA'), 2, 46978),
            (('O', 'NW+', 'NN+'), 6, 61734),
            (('O', 'WW+', 'NN'), 1, 550007),
            (('O', 'WW+', 'NW'), 1, 85467),
            (('O', 'WW+', 'WW'), 1, 801410),
            (('O', 'WW+', 'OO'), 1, 246704),
            (('O', 'WW+', 'AA'), 7, 715656),
            (('O', 'WW+', 'WW+'), 6, 107464),
            (('A', 'NN', 'NN'), 9, 397806),
            (('A', 'NW', 'NN'), 9, 814633),
            (('A', 'NO', 'NO'), 7, 92049),
            (('A', 'OO', 'NN'), 1, 715990),
            (('A', 'OO', 'WW'), 1, 41907),
            (('A', 'AA', 'AA'), 7, 54375),
            (('A', 'NN+', 'NN'), 8, 844810),
            (('A', 'NN+', 'NN+'), 8, 1400488),
            (('A', 'WW+', 'AA'), 1, 766310),
            (('A', 'WW+', 'WW+'), 4, 245586),
            (('A', 'WW+', 'WW+'), 7, 424453),
        ]),
    ],
]

TABLE_3 = [
    [
        (578092, -421908, -301908),
        (576515, -423485, -283485),
        (571563, -428437, -268437),
        (564171, -435829, -255829),
        (554947, -445053, -245053),
        (544304, -455696, -235696),
        (532533, -467467, -227467),
        (519849, -480151, -220151),
        (506413, -493587, -213587),
        (492348, -507652, -207652),
    ],
    [
        ((-541199, -2, 382681), []),
        ((-454586, -2, 442287), []),
        ((-430960, -20436, 450961), [('D', 9, 40633), ('A', 9, 98404)]),
        ((-369781, -93881, 461689), [('D', 9, 186681), ('A', 9, 452097)]),
        ((-237362, -237362, 469745), [('D', 9, 471998), ('A', 9, 1143065)]),
        ((-214262, -260534, 469330), [('D', 9, 518075), ('A', 9, 1254654)]),
        ((-190933, -283427, 468413), [('D', 9, 563594), ('A', 8, 966222), ('A', 9, 371065)]),
        ((-168384, -307001, 466009), [('D', 9, 604511), ('A', 6, 900988), ('A', 7, 463562)]),
        ((-147324, -331916, 461437), [('D', 9, 637999), ('A', 4, 527831), ('A', 5, 859443)]),
        ((-127785, -358154, 454693), [('D', 9, 663986), ('A', 3, 1275923), ('A', 4, 129498)]),
        ((-109906, -385806, 445664), [('D', 9, 681964), ('A', 2, 1422657)]),
        ((-92592, -413726, 435476), [('D', 7, 160627), ('D', 8, 512203), ('A', 2, 1453100)]),
        ((-58956, -469480, 412441), [('D', 3, 406801), ('D', 4, 223417), ('A', 1, 306361), ('A', 2, 1205777)]),
        ((-45491, -500075, 396798), [('D', 1, 344477), ('D', 2, 267189), ('A', 0, 1462066), ('A', 1, 46474)]),
        ((-34318, -532475, 378389), [('D', 0, 595194), ('A', 0, 1506058)]),
        ((-12511, -596167, 339739), [('D', 0, 566057), ('A', 0, 1501963)]),
        ((105882, -894118, 105882), [('D', 0, 366323), ('A', 0, 1366323)]),
    ],
    [
        ((-872653, -165546, 93273), [('DD', 0, 1505553), ('DD', 1, 127251), ('DO', 7, 484943), ('DO', 8, 423346), ('DA', 2, 818176), ('OO', 6, 344247), ('OA', 6, 19320), ('OA', 7, 189809), ('AA', 2, 206837)]),
        ((-142865, -684062, 239818), [('DD', 12, 2382130), ('DD', 13, 53225), ('DO', 6, 3263206), ('DA', 7, 1185182), ('DA', 8, 574102), ('OO', 3, 44207), ('OO', 4, 1271830), ('OA', 6, 821778), ('AA', 6, 511986)]),
        ((-86547, -712038, 234892), [('DD', 13, 23864), ('DD', 14, 2490210), ('DO', 7, 3273139), ('DA', 8, 1426012), ('DA', 9, 289301), ('OO', 4, 1095871), ('OO', 5, 235704), ('OA', 6, 831830), ('AA', 7, 504055)]),
        ((-59640, -726295, 230645), [('DD', 14, 1282026), ('DD', 15, 1250142), ('DO', 7, 2079718), ('DO', 8, 1241226), ('DA', 9, 1705072), ('OO', 5, 1225445), ('OO', 6, 83172), ('OA', 6, 816792), ('AA', 7, 494943)]),
        ((-6818, -753619, 220258), [('DD', 15, 2413371), ('DD', 16, 220795), ('DO', 8, 961276), ('DO', 9, 2351832), ('DA', 10, 1660628), ('OO', 6, 1295325), ('OA', 7, 784915), ('AA', 7, 458046), ('AA', 8, 14752)]),
        ((19277, -766418, 214367), [('DD', 15, 2216998), ('DD', 16, 444051), ('DO', 9, 3313392), ('DA', 10, 381982), ('DA', 11, 1243361), ('OO', 6, 1304513), ('OA', 7, 790482), ('AA', 7, 6974), ('AA', 8, 457527)]),
    ],
    [
        (1005642, [('OA', 0, 2767658), ('WW', 4, 539694), ('WW', 5, 483698), ('WA', 2, 1795410), ('WA', 3, 842384), ('AA', 1, 4193366)]),
    ],
]

def require(test):
    if not test:
        raise ValueError("invalid count certificate")


def check_base(m, vector):
    c = Fraction(-vector[2], UNIT)
    g = Fraction(vector[2] - vector[1], UNIT)
    require(c > 0 and g > 0 and vector[0] - vector[1] == UNIT)
    require((c * 100 / 71)**71 * (g * 100 / 29)**29 >= Fraction(3, 4)**(100*m))


def left_side(stage, x, goal):
    if stage == 1:
        w, other_w = (int(i != 2) for i in x)
        a, other_a = (int(i != 0) for i in x)
        inactive = w * other_w + w * other_a + a * other_w
        optional = a * other_a
        return inactive * goal[0] + goal[1 if optional else 2]
    if stage == 2:
        return goal[max(x)]
    return goal - UNIT * (2**x.count(1) - int(0 not in x))


def list_test(pair, flags):
    return ((not flags.endswith("+") or max(pair) > 0)
            and all(v in MASK[f] for v, f in zip(pair, flags)))


def check_six(goal, terms, previous):
    for (s, a, b), index, n in terms:
        require(s in ("D", "O", "A") and 0 <= index < len(previous) and n >= 0)
        for label in (a, b):
            core = label.removesuffix("+")
            require(len(core) == 2 and all(i in "NWOA" for i in core))
    pairs = list(combinations_with_replacement(range(3), 2))
    count = 0
    for x in combinations_with_replacement(pairs, 3):
        bound = 0
        for order in permutations(x):
            for p, q, r in product(*(permutations(pair) for pair in order)):
                bound += sum(
                    n * previous[index][p[0]]
                    for (s, a, b), index, n in terms
                    if p[1] in MASK[s] and list_test(q, a) and list_test(r, b)
                )
        statuses = tuple(max(pair) for pair in x)
        require(UNIT * 48 * left_side(3, statuses, goal) <= bound)
        count += 1
    return count


def verify(m, table, target):
    require(len(table) == m+1 and len(table[-1]) == 1)
    previous = table[0]
    for row in previous:
        check_base(m, row)
    total = 0
    for stage, size in enumerate((2, m, 3), start=1):
        if m == 2 and stage == 2:
            break
        allowed = "OWA" if stage == 3 else "DOA"
        for goal, terms in table[stage]:
            for flags, index, multiplier in terms:
                require(len(flags) == size - 1 and all(f in allowed for f in flags))
                require(0 <= index < len(previous) and multiplier >= 0)
            for x in combinations_with_replacement(range(3), size):
                bound = sum(
                    multiplier * previous[index][ordering[0]]
                    for flags, index, multiplier in terms
                    for ordering in permutations(x)
                    if all(v in MASK[f] for v, f in zip(ordering[1:], flags))
                )
                require(UNIT * factorial(size) * left_side(stage, x, goal) <= bound)
                total += 1
        previous = [goal for goal, terms in table[stage]]
    goal, terms = table[-1][0]
    if m == 2:
        total += check_six(goal, terms, previous)
    require(goal * (1000-target) > UNIT * target)
    print(f"m={m}, tangents={len(table[0])}, scalar comparisons={total}, "
          f"ratio bound={goal}/{UNIT}")


if __name__ == "__main__":
    verify(2, TABLE_2, 503)
    verify(3, TABLE_3, 501)
