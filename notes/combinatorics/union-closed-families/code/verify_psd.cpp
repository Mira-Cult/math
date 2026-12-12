// Integer verification of the low-entropy region of the two-pair inequality.
// Interval arithmetic adapted from the companion verification program.
// Build with g++ -std=c++17 -O2. No external dependencies.
// Floating point only proposes witnesses. All deciding comparisons are integral.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <iterator>
#include <vector>

namespace {
using Integer = std::int64_t;
using Wide = __int128;
using std::size_t;
using std::min;
using std::max;
using std::array;

constexpr Integer denominator = 100000000;
constexpr Integer scale = Integer(1) << 45;

void require(bool ok, const char* message) {
    if (!ok) {
        std::cerr << "verification failed at " << message << '\n';
        std::exit(1);
    }
}

// Every fixed-point endpoint is an integer in units of 2^(-45).
Integer narrow(Wide a) {
    constexpr Wide bound = Wide(1) << 60;
    require(-bound < a && a < bound, "fixed point range");
    return static_cast<Integer>(a);
}

Integer down(Wide a, Wide b) {
    require(b > 0, "positive divisor");
    return narrow(a / b - (a % b < 0));
}

Integer up(Wide a, Wide b) {
    return -down(-a, b);
}

struct Interval {
    Integer lo, hi;
};

Interval point(Integer value) {
    return {value, value};
}

Interval fraction(Integer a, Integer b = denominator) {
    return {down(Wide(a) * scale, b), up(Wide(a) * scale, b)};
}

constexpr Interval zero{0, 0}, one{scale, scale};
Interval operator+(Interval a, Interval b) {
    return {narrow(Wide(a.lo) + b.lo), narrow(Wide(a.hi) + b.hi)};
}
Interval operator-(Interval a, Interval b) {
    return {narrow(Wide(a.lo) - b.hi), narrow(Wide(a.hi) - b.lo)};
}
Interval operator*(Interval a, Interval b) {
    Wide p = Wide(a.lo) * b.lo, q = Wide(a.lo) * b.hi;
    Wide r = Wide(a.hi) * b.lo, s = Wide(a.hi) * b.hi;
    return {down(min({p, q, r, s}), scale), up(max({p, q, r, s}), scale)};
}
Interval operator*(Integer a, Interval b) {
    return point(narrow(Wide(a) * scale)) * b;
}
Interval operator/(Interval a, Integer b) {
    return {down(a.lo, b), up(a.hi, b)};
}

// Logarithm on [1,2]. Set t=(x-1)/(x+1) <= 1/3. The omitted terms
// after t^31 are at most 2 (1/3)^33 / (33 (1-1/9)) < 2^(-45).
Interval log_center(Integer x) {
    require(scale <= x && x <= 2 * scale, "log range reduction");
    Interval t = fraction(x - scale, x + scale);
    Interval t2 = t * t, p = t, result = zero;
    for (int j = 1; j <= 31; j += 2) {
        result = result + p / j;
        p = p * t2;
    }
    return 2 * result + Interval{0, 1};
}

Interval log_exact(Integer x) {
    require(0 < x && x <= 4 * scale, "positive log argument");
    static const Interval log_two = log_center(2 * scale);
    if (x > 2 * scale) {
        return Interval{log_center(x / 2).lo, log_center((x + 1) / 2).hi} + log_two;
    }
    int power = 0;
    while (x < scale) {
        x *= 2;
        ++power;
    }
    return log_center(x) - power * log_two;
}

Interval logarithm(Interval x) {
    return {log_exact(x.lo).lo, log_exact(x.hi).hi};
}
Interval entropy(Integer x) {
    require(0 <= x && x <= denominator, "entropy range");
    if (x == 0 || x == denominator) return zero;
    Interval p = fraction(x);
    return zero - p * logarithm(p) - (one - p) * logarithm(one - p);
}
constexpr Integer grid[] = {
    0, 10, 100, 500, 1800, 5000, 12000, 25000,
    47000, 80000, 125000, 190000, 280000, 400000, 570000, 800000,
    1100000, 1450000, 1900000, 2400000, 2653494, 3204704, 3806023, 4456809,
    5156363, 5903937, 6698730, 7539891, 8426519, 9357666, 10332333, 11349477,
    12408010, 13506796, 14644661, 15820385, 17032709, 18280336, 19561929, 20876115,
    22221488, 23596607, 25000000, 26430163, 27885565, 29364649, 30865828, 32387498,
    33928027, 35485766, 37059048, 38646187, 40245484, 41855226, 43473690, 45099143,
    46729844, 48364046, 50000000, 51635954, 53270156, 54900857, 56526310, 58144774,
    59754516, 61353813, 62940952, 64514234, 66071973, 67612502, 69134172, 70635351,
    72114435, 73569837, 75000000, 76403393, 77778512, 79123885, 80438071, 81719664,
    82967291, 84179615, 85355339, 86493204, 87591990, 88650523, 89667667, 90642334,
    91573481, 92460109, 93301270, 94096063, 94843637, 95543191, 96193977, 96795296,
    97346506, 97600000, 98100000, 98550000, 98900000, 99200000, 99430000, 99600000,
    99720000, 99810000, 99875000, 99920000, 99953000, 99975000, 99988000, 99995000,
    99998200, 99999500, 99999900, 99999990, 100000000,
};
constexpr Integer sigma[] = {
    0, 10, 100, 500, 1800, 5000, 11999, 24997,
    46989, 79968, 124922, 189819, 279608, 399200, 568375, 796798,
    1093944, 1439474, 1881920, 2371139, 2618206, 3153205, 3733342, 4357083,
    5022777, 5728669, 6472900, 7253513, 8068460, 8915606, 9792735, 10697557,
    11627712, 12580776, 13554271, 14545665, 15552382, 16571807, 17601291, 18638158,
    19679710, 20723235, 21766009, 22805302, 23838389, 24862547, 25875067, 26873255,
    27854439, 28815974, 29755244, 30669672, 31556718, 32413888, 33238736, 34028872,
    34781958, 35495719, 36167947, 36796497, 37379300, 37914361, 38399761, 38833665,
    39214321, 39540065, 39809324, 40020617, 40172557, 40263859, 40293336, 40259905,
    40162587, 40000512, 39772919, 39479160, 39118699, 38691118, 38196116, 37633511,
    37003245, 36305383, 35540115, 34707761, 33808772, 32843729, 31813351, 30718493,
    29560153, 28339475, 27057746, 25716411, 24317069, 22861488, 21351600, 19789525,
    18177564, 17364036, 15588242, 13731690, 12041182, 10331074, 8763007, 7368690,
    6182452, 5104144, 4147021, 3321729, 2548513, 1859971, 1289189, 832380,
    499492, 263270, 117740, 37233, 0,
};
constexpr Integer knots[] = {
    12408010, 33928027, 58144774, 76403393, 86493204, 92460109, 96193977, 98100000,
    99200000, 99600000, 99810000, 99920000, 99988000, 99998200,
};
constexpr size_t nodes = std::size(grid), count = std::size(knots);
constexpr Integer omission = 60000000;
struct Plane {
    Integer left, right, lambda, coefficient[10+count];
};
constexpr Plane planes[] = {
    {0, 2000000, 1800000, {
        -33430, 22140, -11715, -3409651, 163408651, 0, 19818538, -16460921,
        -5355013, -4885437, -4332780, -4400009, -4953780, -32861243, 105503633, -84259179,
        -5824486, -8138117, 3083868, 346825750, 3311282, -4071108, -106776977, -54828662,
    }},
    {2000000, 4000000, 5000000, {
        -255416, 183358, -304715, -8748500, 168747500, 0, -470570, 25238088,
        -41712566, -11944620, -10438126, -10431533, -11030186, -10033080, -9426648, -7954616,
        -5375586, -13644024, 618902441, 942773653, 9757806, -6522633, 0, -194807555,
    }},
    {4000000, 6000000, 8400000, {
        -729008, 528583, -810689, -9237398, 169163405, 0, 214184, 1781080,
        14359695, -44403621, -10077214, -9582781, -9323505, -6838623, -3124991, 2043993,
        19187590, -62313314, 2500000000, 1080421743, 17397298, -14157326, 5983880, -174331239,
    }},
    {6000000, 8000000, 11600000, {
        -1391023, 698712, -402009, -8134330, 168133330, 0, 3584096, 8001393,
        -15470237, 15531662, -41675550, -8491941, -7946894, -4709312, 229217, 14677002,
        -142478982, 752514800, -2500000000, -2500000000, 23207899, -20344436, -4094466, -147801751,
    }},
    {8000000, 10000000, 15000000, {
        -2317504, 850315, -15362, -8304251, 168303251, 0, 14587549, -4940692,
        3683524, -32232675, -8755801, -7901133, -7006698, -697127, 5368191, 36305018,
        -737176486, 535862343, 2500000000, 2500000000, 29762456, -23123160, -2221246, -172590678,
    }},
    {10000000, 12000000, 18200000, {
        -3390683, 957076, 1300583, -4351243, 164350243, 0, 27865060, -1544336,
        792066, -20793789, -4957349, -4091741, -2433336, 1097909, -129825071, 229737761,
        -604794582, 169279864, -348716421, 2500000000, 34588936, -30260036, -16203222, -135711433,
    }},
    {12000000, 14000000, 21300000, {
        -4606485, 1417782, 1702213, -2112200, 162111200, -5130082, 35348663, 1271490,
        3313760, -12665237, -732036, 6458184, 1724973, 25037715, -47792384, -293883117,
        261011035, -54506452, 107316043, -2500000000, 42717309, -41660173, -17035307, -126955234,
    }},
    {14000000, 16000000, 23700000, {
        -5662880, 1659547, 2296579, -1433366, 161432366, -10585449, 41084606, 1028676,
        -2473467, -12753203, -1760070, -655173, 1771541, -5185629, -249009519, 186341754,
        -155040492, 47991305, -1082340875, -2500000000, 43191573, -39446421, -12895871, -129900221,
    }},
    {16000000, 21000000, 25500000, {
        -6509626, 3994915, -1483459, -1890948, 161889948, -7350039, 17678127, 41313681,
        -21702031, -8935678, -6182511, -547622, 2632447, 15011045, 57334923, 1213536,
        139001582, 271634535, 1209734140, 2500000000, 46310990, -54649283, -30596073, -46627288,
    }},
};
constexpr Integer low = 300000, high = 16000000;

struct Node {
    Interval value, log_value, h, s;
};
using Table = array<Node, nodes>;

Table make_table() {
    static_assert(std::size(sigma) == nodes);
    require(grid[0] == 0 && grid[nodes-1] == denominator, "grid endpoints");
    Table table{};
    for (size_t i = 0; i < nodes; ++i) {
        if (i) require(grid[i-1] < grid[i], "grid order");
        Interval value = fraction(grid[i]);
        table[i] = {value, i ? logarithm(value) : zero, entropy(grid[i]), fraction(sigma[i])};
        require(sigma[i] >= 0 && table[i].s.hi <= ((9 * table[i].h + value) / 10).lo,
                "moment upper bound at a node");
    }
    for (Integer b : knots)
        require(std::binary_search(std::begin(grid), std::end(grid), b), "knot on grid");
    return table;
}

using Coefficients = array<Interval,10+count>;

Coefficients coefficients(const Plane& plane) {
    Coefficients c{};
    for (size_t j = 0; j < c.size(); ++j) c[j] = fraction(plane.coefficient[j]);
    return c;
}

Interval potential(Coefficients const& c, Integer x) {
    Interval v = zero;
    for (size_t j = 0; j < count; ++j) {
        Interval hat = fraction(min(x, knots[j])) - fraction(x) * fraction(knots[j]);
        v = v + c[6+j] * hat;
    }
    return v;
}

Interval target(Node a, Node b, Interval va, Interval vb, Coefficients const& c) {
    Interval q = fraction(omission);
    return c[0] + c[1] * (a.value + b.value) + c[2] * a.value * b.value
        + c[3] * (a.h + b.h) + c[4] * (a.value * b.h + b.value * a.h) + c[5] * a.h * b.h
        + va * (b.value - q) + vb * (a.value - q)
        + c[6+count] * (a.s + b.s) + c[7+count] * (a.s * b.value + b.s * a.value)
        + c[8+count] * (a.s * b.h + b.s * a.h) + c[9+count] * a.s * b.s;
}

void scalar_checks(Table const& table) {
    require(low == 300000 && high == 16000000 && omission == 60000000, "problem range");
    Integer previous = 0;
    for (Plane const& plane : planes) {
        require(previous == plane.left && plane.right > previous, "moment partition");
        require(plane.lambda >= 0, "nonnegative tangent point");
        previous = plane.right;
        Coefficients c = coefficients(plane);
        require(c[5].hi <= 0 && c[9+count].hi <= 0, "separate concavity in the moments");
        for (Node const& a : table) {
            Interval curvature = c[3] + c[4] * a.value + c[5] * a.h + c[8+count] * a.s;
            require(curvature.hi <= fraction(8,5).lo, "separate concavity in a cell");
        }
        for (Integer e : {low, high}) for (Integer s : {plane.left, plane.right}) {
            Node mean{fraction(omission),zero,fraction(e),fraction(s)};
            Interval excess = target(mean,mean,zero,zero,c) - (37 * mean.h) / 20;
            require(excess.lo > fraction(1,100000).hi, "integrated margin");
        }
    }
    require(fraction(previous).lo >= ((9 * fraction(high) + fraction(omission)) / 10).hi,
            "moment upper endpoint");
}

// The proposal routine may choose any t,y in (0,1). All subsequent tests
// use exact integers and interval enclosures, even for these values.
Integer interior(double proposal) {
    require(std::isfinite(proposal) && proposal >= 0 && proposal <= 1, "finite proposal");
    return std::clamp(static_cast<Integer>(proposal*scale), Integer(1), scale-1);
}

double center(size_t i) {
    auto angle = [](Integer x) { return std::asin(std::sqrt(double(x)/denominator)); };
    double a = std::sin((angle(grid[i]) + angle(grid[i+1])) / 2);
    return a*a;
}

struct Witness {
    Interval log_first, log_second, log_third, bonus;
};

Witness witness(double x, double y, Integer lambda) {
    double m = x*(1-y)/(1-x*y);
    double lo = 1.e-12, hi = 1.-1.e-12;
    for (int i = 0; i < 60; ++i) {
        double t = (lo+hi)/2;
        double d = (double(lambda)/denominator) * std::sqrt(2.71)
                 * (1-2*t*t) / std::sqrt(1-t*t) + 1.7*(m-t)/(t*(1-t));
        if (d < 0) hi = t;
        else lo = t;
    }
    Interval t = point(interior((lo+hi)/2)), y0 = point(interior(y));
    Interval lambda0 = fraction(lambda);
    Interval log_rest = logarithm(one-t);
    Interval radicand = fraction(271,100)*(one-t*t);
    require(radicand.lo >= 0 && radicand.lo <= 3*scale, "square root range");
    Integer a = 0, b = 2*scale;
    while (b-a>1) {
        Integer m0 = (a+b)/2;
        if (Wide(m0)*m0 <= Wide(radicand.lo)*scale) a = m0;
        else b = m0;
    }
    Interval under = lambda0*t*point(a) - lambda0*lambda0;
    return {logarithm(t), log_rest+logarithm(y0), log_rest+logarithm(one-y0), under};
}

Interval product_entropy(Node x, Node y) {
    if (!x.value.hi || !y.value.hi || (x.value.lo==scale && y.value.lo==scale)) return zero;
    Interval g=x.value*y.value;
    return zero - g*(x.log_value+y.log_value) - (one-g)*logarithm(one-g);
}

Interval score(Node x, Node y, Witness const& w, Interval hg) {
    Interval a = x.value, b = y.value;
    Interval cross = a*(one-b)*w.log_first + (one-a)*b*w.log_second
                   + (one-a)*(one-b)*w.log_third;
    return (17*(x.h+y.h+cross)-hg)/10 + (one-a*b)*w.bonus;
}

void check_cells(Table const& table) {
    array<double,nodes-1> centers{};
    for (size_t i=0; i+1<nodes; ++i) centers[i] = center(i);
    for (Plane const& plane : planes) {
        Coefficients c = coefficients(plane);
        array<Interval,nodes> v{};
        for (size_t i=0; i<nodes; ++i) v[i] = potential(c,grid[i]);
        for (size_t i=0; i+1<nodes; ++i) for (size_t j=0; j<=i; ++j) {
            Witness w = witness(centers[i],centers[j],plane.lambda);
            for (size_t ia : {i,i+1}) for (size_t ib : {j,j+1}) {
                Node x=table[ia], y=table[ib];
                Interval lhs=score(x,y,w,product_entropy(x,y));
                Interval rhs=target(x,y,v[ia],v[ib],c);
                if (lhs.lo < rhs.hi) {
                    std::cerr<<"cell "<<i<<","<<j<<" with corner "<<ia<<","<<ib
                             <<" and plane "<<plane.left<<'\n';
                    require(false,"cell comparison");
                }
            }
        }
    }
}
} // namespace

int main() {
    Table table = make_table();
    scalar_checks(table);
    check_cells(table);
    std::cout << "Verified " << std::size(planes) << " planes and "
              << (nodes-1)*nodes/2 << " cells per plane.\n";
}
