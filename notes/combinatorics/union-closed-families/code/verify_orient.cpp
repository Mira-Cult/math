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
constexpr Integer omission = 59900000, cost = 80000000;
constexpr size_t nodes = std::size(grid), count = std::size(knots);
struct Plane {
    Integer left, right, lambda, coefficient[10+count];
};
constexpr Plane planes[] = {
    {0, 1000000, 1100000, {
        -14576, 11687, -9424, -595694, 155594694, 0, 5009312, -3285573,
        -1307589, -1518479, -1311559, -1301491, -1816613, -826759, -1065142, -2693923,
        -5201376, -12118788, -32140221, 104017204, 1708448, -2084043, -260552768, -39910727,
    }},
    {1000000, 2000000, 2300000, {
        -55390, 43263, -52526, -7093269, 162092269, 0, 37348, -558700,
        33575124, -52035292, -8319360, -8131828, -8777701, -8100652, -8317391, -8568333,
        -10444260, -12219265, 20048419, 596775544, 4432560, -3979769, 0, -136578556,
    }},
    {2000000, 4000000, 5000000, {
        -258953, 212239, -350821, -7093269, 162092269, 0, 24951065, -27774432,
        -11074839, -10522177, -8660137, -8083732, -8470652, -7817323, -7890081, -7285791,
        -5141915, -16057060, 667272242, 992014508, 9668376, -6850353, 0, -185500498,
    }},
    {4000000, 6000000, 8400000, {
        -736293, 532230, -833177, -7093269, 162092269, 0, 19234399, -25079804,
        -11510002, -11346201, -9120636, -8174397, -8261783, -7371148, -6190484, -1898547,
        -98787943, 408382186, 403222307, -2500000000, 15939313, -10647926, 0, -191224107,
    }},
    {6000000, 8000000, 11600000, {
        -1401992, 765647, -653310, -7093269, 162092269, 0, 26930320, -27941004,
        -26266942, 27148795, -35228671, -8703681, -8624004, -7333391, -3971860, 3015346,
        34724046, -704897825, 2500000000, 2500000000, 21266844, -15251201, 0, -173305352,
    }},
    {8000000, 10000000, 15000000, {
        -2334965, 1874586, -3481698, -6368233, 160851883, 0, 11564753, -16168477,
        -6816225, -5991470, -2352046, 290050, 8045410, 16724731, -36730544, 57772630,
        -355869172, 2500000000, 2500000000, 2500000000, 34084392, -28574082, 224442, -188541573,
    }},
    {10000000, 12000000, 18200000, {
        -3425454, 2759483, -5612921, -3454275, 154985880, 0, 20001046, -15486041,
        -7612545, -8277547, -5799459, -3837501, -2024154, 671114, 28024696, -715478711,
        917448706, 2500000000, 2500000000, 2500000000, 32800066, -18642662, 6177321, -196720805,
    }},
    {12000000, 14000000, 21300000, {
        -4674266, 2583770, -2897246, -7093269, 162092269, 0, 36057046, -30904777,
        -11486781, -10632419, -6866551, -3690188, 280075, 7819234, -255434912, 88908491,
        -199436543, 2500000000, 2500000000, 2500000000, 40780344, -30706545, 0, -172208646,
    }},
    {14000000, 16000000, 23700000, {
        -5772792, 2270397, 1074450, -7093269, 162092269, 0, 69377330, -42168810,
        -4167383, -11377958, -4226575, 4425677, 4037779, -8114977, -16291091, 8271971,
        162176133, -143234183, -2500000000, 1536240512, 48239538, -47229516, 0, -132993719,
    }},
    {16000000, 18000000, 26700000, {
        -7293132, 2182529, 2264574, -7093269, 162092269, 0, 68745454, -44409838,
        -11551782, -9803114, -5359527, -1391843, 5669182, -34969999, -288035527, 841048978,
        -2076105679, 1163161927, 2500000000, 2500000000, 50401410, -42810055, 0, -145636399,
    }},
    {18000000, 21000000, 29000000, {
        -8547756, 5920396, -14149141, -7121685, 160433717, 0, -16620066, -2953220,
        230811, 7173421, 14883165, 20451211, -98611112, 508889365, -1884353300, 2500000000,
        2500000000, 2500000000, 2500000000, 2500000000, 72744522, -59500143, 4866133, -199010681,
    }},
    {21000000, 24000000, 31000000, {
        -9685209, 5466599, -11744432, -5219816, 160218816, 0, 41996996, -22678554,
        -1565749, 11795182, 1749172, 32085344, 41725845, -57132461, -1561565128, 2500000000,
        2500000000, 2500000000, 2500000000, 2500000000, 71560161, -58496409, -3130229, -174123520,
    }},
    {24000000, 27000000, 35000000, {
        -12270874, 3865534, -4574605, 2164538, 152834462, 0, 116483313, -39255077,
        140887, 2831737, -14121694, -56909379, 141428666, -533869686, 120569250, 574487561,
        2500000000, 2500000000, 2500000000, 2500000000, 62878076, -43752754, -13749559, -143750692,
    }},
    {27000000, 30000000, 39000000, {
        -15259386, 10669705, -6116109, 6712446, 148286554, 0, 70015648, -19853254,
        45872, -788491, 1276144, 5985433, 20219844, 64405856, 130979646, 32464912,
        294013961, 657066656, 2500000000, 2500000000, 57939147, -75443721, -27693410, -10721631,
    }},
    {30000000, 33000000, 43000000, {
        -94978565, -340708812, -1706204636, -1795520551, 0, -2737329389, -2500000000, -2500000000,
        -1150892198, -250575226, 212713272, 1875301118, -2500000000, -2500000000, -2500000000, -2500000000,
        -2500000000, -2500000000, -2500000000, -2500000000, 2500000000, 2500000000, 2500000000, 0,
    }},
    {33000000, 36000000, 47000000, {
        -195941727, -515367575, -1118207230, -1792222312, 0, -2743061135, -2500000000, -2500000000,
        -1148980914, -250322533, 369079726, -2500000000, -2500000000, -2500000000, -2500000000, -2500000000,
        2500000000, 2500000000, -2500000000, -2500000000, 2500000000, 2500000000, 2500000000, 0,
    }},
    {36000000, 39000000, 51000000, {
        -297157282, -520727802, -1094953869, -1789113942, 0, -2748293552, -2500000000, -2500000000,
        -1147718597, -250100907, 369574928, -2500000000, -2500000000, -2500000000, -2500000000, -2500000000,
        -2500000000, -2500000000, 2500000000, 2500000000, 2500000000, 2500000000, 2500000000, 0,
    }},
};
constexpr Integer low = 100000, high = 35000000;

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
    require(low == 100000 && high == 35000000 && omission == 59900000 && cost == 80000000, "problem range");
    Integer previous = 0;
    for (Plane const& plane : planes) {
        require(previous == plane.left && plane.right > previous, "moment partition");
        require(plane.lambda >= 0, "nonnegative tangent point");
        previous = plane.right;
        Coefficients c = coefficients(plane);
        require(c[5].hi <= 0 && c[9+count].hi <= 0, "separate concavity in the moments");
        for (Node const& a : table) {
            Interval curvature = c[3] + c[4] * a.value + c[5] * a.h + c[8+count] * a.s;
            require(curvature.hi <= (fraction(3,4)+fraction(cost)).lo, "separate concavity in a cell");
        }
        for (Integer e : {low, high}) for (Integer s : {plane.left, plane.right}) {
            Node mean{fraction(omission),zero,fraction(e),fraction(s)};
            Interval excess = target(mean,mean,zero,zero,c) - (one+fraction(cost))*mean.h;
            require(excess.lo > fraction(1,1000000).hi, "integrated margin");
        }
    }
    require(fraction(previous).lo >= ((9 * fraction(high) + fraction(omission)) / 10).hi,
            "moment upper endpoint");
}

// The proposal routine supplies two interior probabilities. Each numerical
// estimate undergoes integer interval verification below.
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

Integer root_floor(Integer value) {
    require(value >= 0 && value <= 4*scale, "square root range");
    Integer a=0, b=2*scale+1;
    while (b-a>1) {
        Integer middle=(a+b)/2;
        if (Wide(middle)*middle <= Wide(value)*scale) a=middle;
        else b=middle;
    }
    return a;
}

Interval power_three_halves(Interval x) {
    require(x.lo>=0, "nonnegative base");
    return x*Interval{root_floor(x.lo),root_floor(x.hi)+1};
}

Witness witness(double x, double y, Integer lambda) {
    using std::sqrt;
    using std::log;
    double mixed=(x*(1-y)+y*(1-x))/(1-x*y), orientation=x*(1-y)/((1-x*y)*mixed);
    double t0=mixed, s0=orientation, epsilon=1.e-13, c=0, cp=0;
    double weight=double(lambda)/denominator, penalty=2*double(cost)/denominator;
    auto update_c = [&]() {
        double a=1-s0*s0,b=1-s0*(1-s0),d=s0*(2-s0);
        c=(a*sqrt(a)+2*b*sqrt(b)+d*sqrt(d))/3;
        cp=-s0*sqrt(a)+(2*s0-1)*sqrt(b)+(1-s0)*sqrt(d);
    };
    auto derivative_denominator = [&]() {
        double a=1-t0*t0,b=t0*c,g=a*sqrt(a)+b*b*b;
        return g*sqrt(max(1.e-25,-2*log(g)));
    };
    for (int iteration=0; iteration<3; ++iteration) {
        update_c();
        double lo=epsilon, hi=1-epsilon;
        for (int j=0; j<42; ++j) {
            t0=(lo+hi)/2;
            double d=weight*3*t0*(sqrt(1-t0*t0)-t0*c*c*c)/derivative_denominator()
                    + penalty*(mixed-t0)/(t0*(1-t0));
            if (d<0) hi=t0;
            else lo=t0;
        }
        lo=epsilon;
        hi=1-epsilon;
        for (int j=0; j<42; ++j) {
            s0=(lo+hi)/2;
            update_c();
            double d=-weight*3*t0*t0*t0*c*c*cp/derivative_denominator()
                    + penalty*mixed*(orientation-s0)/(s0*(1-s0));
            if (d<0) hi=s0;
            else lo=s0;
        }
    }

    Interval t=point(interior(t0)), s=point(interior(s0));
    Interval C=(power_three_halves(one-s*s)+2*power_three_halves(one-s*(one-s))
               +power_three_halves(one-(one-s)*(one-s)))/3;
    Interval tc=t*C;
    Interval g=power_three_halves(one-t*t)+tc*tc*tc;
    Interval radicand=zero-2*logarithm(g);
    Interval f_lower=point(root_floor(max(Integer(0),radicand.lo)));
    Interval l=fraction(lambda);
    Interval log_mixed=logarithm(t);
    return {log_mixed+logarithm(s), log_mixed+logarithm(one-s),
            logarithm(one-t), l*f_lower-l*l};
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
    return 2*fraction(cost)*(x.h+y.h+cross) + (fraction(3,4)-fraction(cost))*hg
          + (one-a*b)*w.bonus;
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
