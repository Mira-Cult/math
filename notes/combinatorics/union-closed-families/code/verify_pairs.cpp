// Integer verification for the three upper entropy ranges of the pair argument.
// Build with g++ -std=c++17 -O2. No external dependencies.
// Floating point only proposes witnesses. All deciding comparisons are integral.
#include <algorithm>
#include <array>
#include <cmath>
#include <limits>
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
using std::vector;
using List = vector<Integer>;

constexpr Integer denominator = 100000000;
constexpr Integer scale = Integer(1) << 40;

void require(bool ok, const char* message) {
    if (!ok) {
        std::cerr << "verification failed at " << message << '\n';
        std::exit(1);
    }
}

// Every fixed-point endpoint is an integer in units of 2^(-40).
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
// after t^31 are at most 2 (1/3)^33 / (33 (1-1/9)) < 2^(-40).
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

// Stored numbers below are integers divided by 10^8.
// Plane coefficients in order are a0,...,a5, knot values of W, knot values of V.
struct Plane {
    Integer left, right;
    List coefficients;
};
struct Block {
    List grid, knots;
    vector<Plane> planes;
};
const Block lower{
    {
        0, 10, 100, 2500, 10000, 80000, 160000, 500000,
        850000, 1200000, 1700000, 2300000, 3806023, 6698730, 10332333, 14644661,
        19561929, 25000000, 30865828, 37059048, 43473690, 50000000, 56526310, 60000000,
        61848035, 63652363, 65412986, 67129902, 68803113, 70432618, 72018416, 73560509,
        75058895, 76513576, 77924551, 79291819, 80615382, 81895239, 83131389, 84323834,
        85472573, 86577605, 87638932, 88656553, 89630467, 90560676, 91447179, 92289976,
        93089066, 93844451, 94556130, 95224102, 95848369, 96428930, 96965785, 97458933,
        97908376, 98314113, 98676144, 98994468, 99269087, 99500000, 99920000, 99997500,
        99999990, 100000000
    }, {
        19561929, 37059048, 50000000, 56526310, 60000000, 63652363, 68803113, 72018416,
        77924551, 83131389, 86577605, 90560676, 93089066, 96428930, 98314113, 99500000,
        99920000, 99997500
    }, {
        {16000000, 18000000, {
            -12184083, 11183205, -10183486, 12140228, 157859747, -84447655, -5050052, -12895554,
            -16024485, -15810293, -14817023, -15539049, -15310917, -15170980, -14779998, -15054279,
            -15555766, -15538848, -13593361, -8585346, -5277528, -1909518, -934541, -89751,
            23573001, 5563435, 5382503, 2536064, 5317110, 3078686, 2204158, 1730841,
            -188760, -1115364, -837052, 2585440, 3466236, 1152843, 613602, 228612,
            -996964, 28429
        }},
        {18000000, 20000000, {
            -13552338, 12635143, -11796487, 11066172, 158933803, -73297257, -5122467, -16216965,
            -19486940, -20184160, -19313283, -19027724, -18614632, -18313284, -18339499, -18411261,
            -17688008, -17341674, -14176518, -9150819, -4923008, -1253574, -625029, -80079,
            20163048, 2709285, 4117479, 2756080, 1942919, 664985, 479900, -57891,
            0, -216519, -3144927, 5140297, 3862612, 2616121, 2315071, 1983694,
            -214878, -108459
        }},
        {20000000, 24000000, {
            -14285338, 12949626, -11754961, 10388611, 159611364, -62070247, -4383672, -10818328,
            -20476098, -20923087, -20755740, -20514776, -18664100, -19758525, -19791626, -19893691,
            -20036825, -17696908, -14614533, -9513427, -5487664, -1320885, -844526, -86938,
            16543425, 15119158, 2086744, -3031304, -2862922, -1342884, -10853, -3009437,
            -2528361, -2362485, -398969, 2616820, 2050226, 1091106, -280512, 1730821,
            -585566, 21985
        }},
        {24000000, 28000000, {
            -15406859, 13731086, -12299042, 8740409, 161259566, -49985283, -5159251, -19082328,
            -22359457, -23717329, -23567937, -23910264, -22792131, -23601046, -22661594, -22846272,
            -22709545, -18658107, -15327145, -9988306, -5096138, -954109, -812609, -85941,
            10132964, 4975310, 730693, -891695, -6074106, -1499984, -4727320, -3113320,
            -4305619, -3343692, 1571541, 1140564, 549946, 0, 1318170, 2042553,
            -453130, 18523
        }},
        {28000000, 33000000, {
            -16776066, 14801657, -13133395, 7145249, 162854726, -40518392, -5926169, -18188358,
            -24175278, -25326202, -26247180, -26247913, -25818844, -26492245, -26928329, -26529486,
            -24296202, -20041018, -16345843, -10125522, -5568807, -771849, -831613, -86535,
            6357093, 0, -1677412, -7299906, -8530324, -6976712, -8020941, -5960527,
            -3878092, 0, 1143636, 955660, 114612, -408131, 0, 2089755,
            -406536, 15818
        }},
        {33000000, 38000000, {
            -18128125, 17104288, -16367702, 7801319, 157664811, -27887974, -4925392, -23969643,
            -24332384, -25949790, -28226779, -23945493, -24778517, -25330559, -28212336, -25127693,
            -22171973, -17964479, -14554663, -8547496, -3729017, 738094, 29980, 61484,
            788873, 2311704, -3315427, -3897829, -3091653, -10446070, -9417374, -7798160,
            0, 0, -191840, -154837, -272411, 429621, 1992172, 3221916,
            568890, 162029
        }},
        {38000000, 42000000, {
            -18732988, 18083343, -17642801, 9071896, 153191267, -21216703, -1486405, -15761674,
            -20041434, -21331974, -23844604, -22965982, -24165169, -25972948, -26431402, -23353955,
            -20711536, -16651908, -13203686, -6201274, -262869, 2799468, 2180415, 128685,
            503659, -8677717, -7202718, -8774640, -4493618, -9054807, -7500450, -4291991,
            -757233, -849661, -487150, -338822, -797149, 4304968, 5729950, 5611593,
            3868015, 203765
        }},
        {42000000, 46000000, {
            -19189348, 17873899, -16613793, 9203234, 152961021, -19272436, -188264, -15103391,
            -19133559, -21437028, -26225049, -24074985, -26498648, -28515318, -27624539, -23871794,
            -21414340, -16796829, -13052185, -6858572, -3451378, -35346, 140319, 37871,
            5994, -10088620, -9856590, -9262831, -4921261, -8576254, -5341107, -2087547,
            -665524, -1510890, -1016361, -1201535, -628764, 2044932, 732030, 1427731,
            499030, 55375
        }},
    }
};
const Block middle{
    {
        0, 10, 2500, 80000, 500000, 1700000, 4951557, 7663790,
        10908426, 14644661, 18825510, 23398396, 28305813, 33486047, 38873953, 43000000,
        44250000, 45500000, 46750000, 48000000, 49250000, 50500000, 51750000, 53000000,
        54250000, 55500000, 56750000, 58000000, 59250000, 60500000, 61750000, 63000000,
        64250000, 65500000, 66750000, 68000000, 69250000, 70500000, 71750000, 73000000,
        74250000, 75500000, 76750000, 78000000, 79250000, 80500000, 81750000, 83000000,
        85355339, 89091574, 92336210, 95048443, 98300000, 99500000, 99920000, 99997500,
        99999990, 100000000
    }, {
        18825510, 38873953, 50500000, 56750000, 60500000, 64250000, 68000000, 73000000,
        78000000, 83000000, 89091574, 92336210, 95048443, 98300000, 99500000, 99920000,
        99997500
    }, {
        {46000000, 50000000, {
            -23970748, 23741666, -23704517, 1448400, 165721931, -17461633, -9287900, -31656983,
            -36889776, -39899887, -36041506, -36605765, -38143047, -38046031, -34804995, -31144802,
            -23192309, -19552394, -12198625, -6803690, -1734644, -325308, -26849, 8687283,
            -2771667, -2677149, -1398891, -5990802, -4865594, -2089995, 0, -360378,
            991226, 810939, 3795089, 2214181, 3320066, 364245, 119126, 23622
        }},
        {50000000, 53000000, {
            -24311607, 24155071, -24151716, 3324339, 161653097, -15177131, -7721361, -28290952,
            -27612849, -37995992, -33476731, -34846019, -37583900, -36206728, -33036471, -29253154,
            -21721659, -17101380, -11595250, -4919987, -1664602, -302373, 250, 10999315,
            -3956896, -3295076, -1327142, -6424664, -4489367, -570832, -164756, -585283,
            1066, 356004, 465908, 1474278, 687154, 2236481, 2309222, 2348845
        }},
        {53000000, 55000000, {
            -24604118, 24475196, -24473681, 5473871, 157536089, -13880646, -5397550, -28605872,
            -32902858, -33427917, -33475894, -35358003, -35392993, -34403678, -30536373, -30428243,
            -21357693, -22798867, -10782633, -12667602, -1603615, -276380, -13172, 12746122,
            -2511443, -2621499, -3580235, -3794831, -1422636, -673090, 0, 0,
            6275985, 2445364, 9410950, 1227577, 10395954, 6505160, 89008, 5855
        }},
        {55000000, 57000000, {
            -24575403, 24485868, -24484476, 8386402, 152123369, -12786515, 2280700, -22343770,
            -29094247, -31803784, -28173357, -31510932, -32245574, -30365867, -28162655, -24062066,
            -18692867, -14889072, -9884736, -4099484, -1317519, -250175, -1701, 9761813,
            -5226266, -3047923, -1925032, -5823099, -2097682, -765255, -1275533, -736969,
            1403305, 184521, 1503764, 1940518, 510249, 223265, 3079281, 3126541
        }},
        {57000000, 60000000, {
            -24681140, 24657495, -24657340, 10893940, 147329717, -11609907, 1026327, -20342777,
            -26036666, -26325140, -27352200, -29790298, -29693505, -28257163, -25532590, -24394378,
            -23203168, -12998758, -10701950, -4447873, -1368503, -251289, -10228, 16262686,
            -159392, -3441731, -4571206, -3658788, -1088308, -748684, -826525, -1553440,
            1909267, 7165966, -362664, 6965351, 9908065, 6618580, 6697012, 6734585
        }},
    }
};
const Block upper{
    {
        0, 10, 2500, 80000, 500000, 1700000, 4951557, 7663790,
        10908426, 14644661, 18825510, 23398396, 28305813, 33486047, 38873953, 43000000,
        44250000, 45500000, 46750000, 48000000, 49250000, 50500000, 51750000, 53000000,
        54250000, 55500000, 56750000, 58000000, 59250000, 60500000, 61750000, 63000000,
        64250000, 65500000, 66750000, 68000000, 69250000, 70500000, 71750000, 73000000,
        74250000, 75500000, 76750000, 78000000, 79250000, 80500000, 81750000, 83000000,
        85355339, 89091574, 92336210, 95048443, 98300000, 99500000, 99920000, 99997500,
        99999990, 100000000
    }, {
        18825510, 38873953, 50500000, 56750000, 60500000, 64250000, 68000000, 73000000,
        78000000, 83000000, 89091574, 92336210, 95048443, 98300000, 99500000, 99920000,
        99997500
    }, {
        {60000000, 61000000, {
            -26378069, 26354261, -26353947, 36169586, 105571214, -11590644, 19980976, 1755132,
            -2576087, -2168512, -3644459, -5593938, -5806381, -5152460, -4805924, -5609064,
            -3190662, -3557578, -1810487, -986506, -8009257, 32780, 2349, 26540236,
            3530110, -2717471, -3593004, -1877551, 343531, 919570, 875791, 999308,
            4670622, 4892572, 8374384, 9361324, 13023909, 21328390, 111673, 16309920
        }},
        {61000000, 62000000, {
            -26439496, 26409171, -26408875, 20068857, 132257194, -11257233, 10125622, -17227595,
            -22418141, -18192198, -23475836, -23180042, -22174665, -20413626, -18925365, -16472424,
            -11919876, -9758617, -5393232, -2708249, -637473, -120369, -3025, 28456634,
            11275848, -2130906, -5824521, -126155, 395600, 430279, 351456, 1255427,
            2453186, 2479039, 5279216, 1228876, 6418702, 226290, 88751, 13020958
        }},
        {62000000, 63000000, {
            -26588398, 26551810, -44169405, 41546667, 113268024, -27212010, 26632987, 3318264,
            3565861, 4960065, 334507, 404733, 1021084, 1905858, 2145524, 3529864,
            4631653, 5590754, -4979071, 8820329, 8988758, 3170701, 159631, 37273969,
            382055, -3248976, -4559262, 0, 67613, -358973, -1092189, -780614,
            -1273424, -310760, 299623, 10634632, -7007469, -7876728, 9775945, 12561538
        }},
        {63000000, 64000000, {
            -26585339, 26546402, -52789687, 41547372, 120975063, -34066828, 28084086, 1824414,
            -369828, 4182210, 235086, 478713, 1614710, 2822884, 3125019, 5730078,
            6893156, 8150641, 10363761, 11781651, 13160708, 3838213, 180491, 45476631,
            11391161, 204026, -3754191, 98864, 0, -906416, -1928307, -1501532,
            -3792778, -1907221, -1472406, -1675777, 302396, -11664802, 1040323, 1317473
        }},
        {64000000, 65000000, {
            -26673296, 26635868, -45054986, 55132845, 90527920, -26278484, 45534941, 19939974,
            20833712, 19331370, 15466026, 15224870, 15658104, 15642658, 9506580, 13483549,
            13140556, 12038229, 12338311, 10343430, 10106633, 3349561, 165221, 56032559,
            -797875, -4926572, -3376910, -1684, 0, -700465, -1585412, 3318067,
            409035, -1336876, 400725, -980857, 2401200, -8008951, -2769172, 10994660
        }},
        {65000000, 66000000, {
            -26604787, 26572492, -26572192, 48775623, 83779353, -9989710, 57172382, 14873017,
            17526186, 12432892, 8691204, 8351216, 8308034, 7932942, 7407978, 7007313,
            5290296, 3869130, 3642131, 1451268, 888137, 208889, 10458, 50196351,
            35744371, -8471474, -3623079, -270512, 0, -114400, -111531, -192942,
            215436, 589096, 2943818, 3566632, 6508606, 193069, 66385, 9239885
        }},
        {66000000, 66800000, {
            -26791372, 26764983, -62007207, 53222793, 108128645, -38554225, 63495324, 20263795,
            21626861, 13410662, 13625205, 13197782, 14627550, 15803059, 16539554, 16981392,
            18280947, 12633671, 18802294, 18124695, 12786675, 418368, 73621, 54106930,
            -4155938, 3489862, 0, -366755, 0, 1441641, -3307491, -4959027,
            -5080097, -8832386, -5040606, -9148190, -8835068, -5550600, -80490, -45211
        }},
        {66800000, 67200000, {
            -26765735, 26743486, -26743174, 33391015, 109218746, -9585504, 52505195, -3137432,
            -4564422, -7978523, -8553077, -8189540, -7713344, -6968061, 20244473, -5898551,
            -3914059, -4458802, -2196692, -1274229, -359041, -1690538, 1270, 46316529,
            -2903569, -4516274, -1132141, -350089, -182095, -253698, -258247, 56469016,
            2250395, 876340, 8142376, 7463988, 12559977, 14269574, 1620678, 15538868
        }},
        {67200000, 67301200, {
            -26800038, 26778705, -26778446, 40451726, 97422663, -9524597, 80236936, 5559117,
            1368756, 580715, -483467, -643435, -1049848, -1136404, -4036890, -9170153,
            -2552618, -26916379, -765693, 802386, 132401, 3097, 9177, 115814821,
            478723, -2965067, 0, 0, 46448, 376991, 908180, 5468112,
            53029571, 8974716, 25160134, 11760221, 443326, 10466659, 18028255, 7098
        }},
    }
};

constexpr Integer q0 = 60000000;
constexpr Integer low = 16000000;
constexpr Integer high = 67301200;
constexpr Integer transition = 60000000;

struct Potentials {
    Interval w, v, u;
};

// Piecewise linear functions vanish at 0 and 1. U at each knot is
// min(left * V, right * V), so E[V(X)h(Y) - U(X)] is nonnegative.
Potentials interpolate(const Block& block, const Plane& plane, Integer x) {
    Potentials result{zero, zero, zero};
    const auto& knots = block.knots;
    size_t n = knots.size();
    for (size_t i = 0; i < n; ++i) {
        Integer l = i > 0 ? knots[i-1] : 0;
        Integer k = knots[i], r = i+1 < n ? knots[i+1] : denominator;
        if (x <= l || x >= r) continue;
        Interval hat = x <= k ? fraction(x-l,k-l) : fraction(r-x,r-k);
        Integer v = plane.coefficients[6+n+i];
        result.w = result.w + hat * fraction(plane.coefficients[6+i]);
        result.v = result.v + hat * fraction(v);
        result.u = result.u + hat * fraction(v) * fraction(v >= 0 ? plane.left : plane.right);
    }
    return result;
}

Interval target(const Block& block, const Plane& plane, Integer a, Integer b) {
    const List& c = plane.coefficients;
    Interval x = fraction(a), y = fraction(b), h = entropy(a), k = entropy(b);
    Potentials left = interpolate(block, plane, a), right = interpolate(block, plane, b);
    return fraction(c[0]) + fraction(c[1]) * (x + y) + fraction(c[2]) * x * y
        + fraction(c[3]) * (h + k) + fraction(c[4]) * (x * k + y * h)
        + fraction(c[5]) * h * k + left.w * (y - fraction(q0))
        + right.w * (x - fraction(q0)) + left.v * k + right.v * h - left.u - right.u;
}

void check_data(const Block& block, Integer& previous) {
    const List& grid = block.grid;
    require(grid.size() > 1 && grid.front() == 0 && grid.back() == denominator,
            "grid endpoints");
    for (size_t i = 1; i < grid.size(); ++i)
        require(grid[i-1] < grid[i], "strict grid order");
    Integer last = 0;
    for (Integer k : block.knots) {
        require(k > last && k < denominator && std::binary_search(grid.begin(), grid.end(), k),
                "knot on grid");
        last = k;
    }
    Interval q = fraction(q0);
    require(!block.planes.empty(), "nonempty block");
    for (const Plane& plane : block.planes) {
        const List& c = plane.coefficients;
        require(plane.left == previous && plane.right > previous, "entropy coverage");
        previous = plane.right;
        require(c.size() == 6 + 2 * block.knots.size(), "plane size");
        require(c[5] <= 0, "nonpositive quadratic term");
        for (Integer y : grid) {
            Interval coeff = fraction(c[3]) + fraction(c[4]) * fraction(y)
                + fraction(c[5]) * entropy(y) + interpolate(block, plane, y).v;
            require(coeff.hi <= fraction(17,10).lo, "separate concavity");
        }
        for (Integer endpoint : {plane.left, plane.right}) {
            Interval e = fraction(endpoint);
            Interval slack = fraction(c[0]) + 2 * fraction(c[1]) * q + fraction(c[2]) * q * q
                + 2 * (fraction(c[3]) + fraction(c[4]) * q) * e
                + fraction(c[5]) * e * e - (37 * e) / 20;
            require(slack.lo > fraction(1,100000).hi, "scalar slack");
        }
    }
}

// Positive nominal weights and signal thresholds proposed using floating point.
// Their accuracy is immaterial because all later tests are integral.
using Weights = array<Integer,4>;
using Guess = array<double,4>;
struct Cell {
    Weights z;
    Integer signal;
    List d;
};

Integer propose(double x, Integer low_bound, Integer high_bound) {
    require(std::isfinite(x) && x >= -1 && x <= 10, "finite proposal");
    return std::clamp(static_cast<Integer>(x * scale), low_bound, high_bound);
}

double center(Integer left, Integer right) {
    auto angle = [](Integer x) { return std::asin(std::sqrt(double(x) / denominator)); };
    double s = std::sin((angle(left) + angle(right)) / 2);
    return s * s;
}

Cell nominal(const Block& block, double x, double y) {
    double g = x*y, w = 1-g;
    Guess r{0,x*(1-y)/w,y*(1-x)/w,(1-x)*(1-y)/w};
    double mix = r[1]+r[2];
    bool signal = block.planes.front().left >= transition;
    double gain = signal ? 1+(25./64)*(1/mix-1) : 1;
    double v0 = 0, v = 0;
    Guess b{};
    for (int i : {1,2}) for (int j : {1,2}) {
        double p = g + w*r[i]*r[j]*gain;
        v0 -= std::log(p)/4;
        v -= std::log1p(-p)/4;
        b[i] += gain*r[j]*(std::log1p(-p)-std::log(p))/4;
    }
    Guess z{min(1.,std::sqrt(g)*std::exp(v0/1.7))};
    for (int i = 1; i <= 3; ++i) z[i] = std::sqrt(w)*r[i]*std::exp((v+b[i])/1.7);
    if (block.planes.front().left == low) {
        z[3] *= std::exp(.2*b[1]/1.7 * max(0.,1-y/.03));
        z[0] *= std::exp(.55*max(0.,z[1]+z[2]+z[3]-1)*(1-g)*min(1.,g/.4));
    }
    Cell result{};
    for (int i = 0; i < 4; ++i) result.z[i] = propose(z[i], 1, 2*scale);
    result.signal = signal ? propose(mix, 1, scale-1) : 0;
    return result;
}

Interval score(Weights z, Integer a, Integer b) {
    Interval x = fraction(a), y = fraction(b);
    return (17 * (entropy(a) + entropy(b) + x*y*log_exact(z[0])
        + x*(one-y)*log_exact(z[1]) + (one-x)*y*log_exact(z[2])
        + (one-x)*(one-y)*log_exact(z[3]))) / 10;
}

Cell make_cell(const Block& block, size_t i, size_t j) {
    const auto& grid = block.grid;
    Cell cell = nominal(block, center(grid[i],grid[i+1]), center(grid[j],grid[j+1]));
    for (Integer z : cell.z) require(0 < z && z <= 2*scale, "positive weight");
    for (const Plane& plane : block.planes) {
        require((plane.left >= transition && cell.signal > 0 && cell.signal < scale)
                || (plane.right <= transition && cell.signal == 0), "signal range");
        Integer d = 1000*scale;
        for (size_t u : {i,i+1}) for (size_t v : {j,j+1}) {
            Integer x = grid[u], y = grid[v];
            d = min(d, (score(cell.z,x,y)-target(block,plane,x,y)).lo);
        }
        require(-1000*scale < d && d <= 1000*scale, "corner bound");
        cell.d.push_back(d);
    }
    return cell;
}

struct Terms {
    Integer all, none;
    Weights single;
};

// p is the larger of two masses in units of 2^(-40).
// Multiply z*w by (39+25/p)/64. Before division all products
// are below 2^127 since z,w <= 2*scale.
Integer same(Integer z, Integer w, Integer p) {
    Wide a = Wide(z)*w;
    Wide quotient = (a*scale+p-1)/p;
    return up(39*a+25*quotient,64*scale);
}

// A mixed status under threshold x paired with an inactive one under y.
// The extra overlap is (x-y)_+ / (x*(1-y)) in probability units.
Integer different(Integer mixed_sum, Integer inactive, Integer x, Integer y) {
    Integer a = up(Wide(mixed_sum)*inactive,scale);
    Integer extra = up(Wide(max(Integer(0),x-y))*scale*scale,Wide(x)*(scale-y));
    require(0 <= extra && extra <= scale, "mixed-inactive overlap");
    return up(Wide(a)*(39*scale+25*extra),64*scale);
}

Terms coefficients(const Cell& left, const Cell& right) {
    const auto& z = left.z;
    const auto& w = right.z;
    Integer p = left.signal, q = right.signal;
    Terms t{};
    t.all = up(Wide(z[0])*w[0],scale);
    if (p == 0) {
        t.none = up(Wide(z[3])*(w[1]+w[2]+w[3])+Wide(w[3])*(z[1]+z[2]),scale);
    } else {
        t.none = same(z[3],w[3],scale-min(p,q))
            + different(z[1]+z[2],w[3],p,q) + different(w[1]+w[2],z[3],q,p);
    }
    for (int i = 0; i < 4; ++i)
        t.single[i] = same(z[1+i/2],w[1+i%2],p == 0 ? scale : max(p,q));
    return t;
}

// Obtain a short interval for log(x / scale) without a floating point
// assumption. Write x/scale = 2^e * (1+j/2048) * (1+r),
// 0 <= r < 1/2048. Use r-r^2/2 <= log(1+r) <= r-r^2/2+r^3/3.
struct LogTable {
    static constexpr Integer base = 2048;
    array<Interval,base> table;
    array<Interval,63> powers;
    LogTable() {
        for (Integer j = 0; j < base; ++j)
            table[j] = log_center(scale+j*(scale/base));
        Interval log_two = log_center(2*scale);
        for (Integer n = 0; n < 63; ++n) powers[n] = (n-40)*log_two;
    }
    Interval operator()(Integer x) const {
        require(x > 0, "positive logarithm");
        using Word = unsigned long long;
        static_assert(std::numeric_limits<Word>::digits == 64, "64-bit word");
        int n = 63-__builtin_clzll(static_cast<Word>(x));
        Word y = static_cast<Word>(x) << (63-n);
        // y = (base+j) * 2^52 * (1+r), since base=2^11.
        Integer j = static_cast<Integer>(y >> 52)-base;
        Integer k = static_cast<Integer>((y >> 12) & (scale-1))/(base+j);
        // k=floor(r*scale) < 2^29. No product below exceeds 2^59.
        constexpr Integer cube = 3*base*base*base;
        constexpr Integer tail = (scale+cube-1)/cube;
        Integer l = k-(k*k+2*scale-1)/(2*scale);
        Integer u = k+1-k*k/(2*scale)+tail;
        return {table[j].lo+powers[n].lo+l, table[j].hi+powers[n].hi+u};
    }
};

const LogTable fast_log;

Integer entropy_lower(Integer x) {
    if (x == 0 || x == scale) return 0;
    return -up(Wide(x)*fast_log(x).hi+Wide(scale-x)*fast_log(scale-x).hi,scale);
}

// Upper bound for 17 log N with coefficients A, B, C_i
// max_{0<=t<=1} inf_{r,m} [ t L_A(r,m) + (1-t)L_B(r,m) - 3h(t) ].
// Any r>0 and positive simplex m can be used on each dyadic interval.
// The expression in brackets is convex in t, so endpoints suffice.
struct NormCheck {
    Terms terms;
    Integer bound;
    Integer a, b;
    Weights c;

    NormCheck(Terms weights, Integer cap)
        : terms(weights), bound(cap), a(17*fast_log(terms.all).hi),
          b(17*fast_log(terms.none).hi) {
        for (int i = 0; i < 4; ++i) c[i] = 17*fast_log(terms.single[i]).hi;
    }

    // Choose approximate conditional probabilities. There is no convergence
    // test, and the returned probabilities are rounded to positive integers.
    Guess propose_labels(int depth, Integer odds, Guess m) const {
        double r = double(odds)/scale;
        int rounds = depth < 2 ? 4 : depth < 6 ? 5 : depth < 12 ? 6 : 14;
        for (int j = 0; j < rounds; ++j) {
            double sum = double(terms.none);
            for (int i = 0; i < 4; ++i) {
                m[i] = double(terms.single[i])
                    * std::pow((r+m[i])/max(1.e-15,1-m[i]),5./17);
                sum += m[i];
            }
            for (double& x : m) x /= sum;
        }
        return m;
    }

    bool endpoint(Integer t, Integer left, Integer right) const {
        return Wide(t)*left + Wide(scale-t)*right
            <= Wide(scale)*(bound + 3*entropy_lower(t));
    }

    bool check(int depth, Integer l, Integer u, Guess m) const {
        Integer t = (l+u)/2;
        require(depth <= 20 && 0 < t && t < scale, "dyadic trial point");
        Wide ratio = Wide(t)*scale/(scale-t);
        require(0 < ratio && ratio <= (Wide(1)<<61), "trial odds");
        Integer odds = static_cast<Integer>(ratio);
        m = propose_labels(depth,odds,m);
        Integer left = a-20*fast_log(odds).lo;
        Integer common = 0, best = -10000*scale;
        Integer remaining = scale;
        for (int i = 0; i < 4; ++i) {
            Integer mi = propose(m[i]*(1-8.e-9)+1.e-9,1,remaining-(4-i));
            remaining -= mi;
            require(0 < mi && mi < scale, "positive trial mass");
            Integer top = fast_log(odds+mi).hi;
            Interval bottom = fast_log(scale-mi);
            left += 5*top;
            common += 5*bottom.hi;
            best = max(best,c[i]-17*fast_log(mi).lo+5*(top-bottom.lo));
        }
        require(remaining > 0, "positive residual trial mass");
        Integer right = common + max(best,b-17*fast_log(remaining).lo);
        if (endpoint(l,left,right) && endpoint(u,left,right)) return true;
        if (depth == 20) return false;
        return check(depth+1,l,t,m) && check(depth+1,t,u,m);
    }
};

size_t verify(const Block& block) {
    vector<Cell> cells;
    for (size_t i = 0; i+1 < block.grid.size(); ++i)
        for (size_t j = 0; j <= i; ++j) cells.push_back(make_cell(block,i,j));
    size_t checked = 0;
    for (size_t i = 0; i < cells.size(); ++i) {
        const Cell& a = cells[i];
        for (size_t j = 0; j <= i; ++j) {
            const Cell& b = cells[j];
            Integer bound = 2000*scale;
            for (size_t k = 0; k < block.planes.size(); ++k) bound = min(bound,a.d[k]+b.d[k]);
            NormCheck test(coefficients(a,b),10*bound);
            if (!test.check(0,0,scale,Guess{.15,.15,.15,.15})) {
                std::cerr << "pair " << i << ' ' << j << '\n';
                require(false, "four-orientation inequality");
            }
            ++checked;
        }
    }
    std::cout << "Verified " << block.planes.size() << " intervals with " << cells.size()
              << " cells and " << checked << " cell pairs.\n";
    return checked;
}

} // namespace

int main() {
    Integer previous = low;
    for (const Block* block : {&lower,&middle,&upper}) check_data(*block,previous);
    require(previous == high && entropy(q0).hi < fraction(high).lo, "entropy cap");
    size_t total = 0;
    for (const Block* block : {&lower,&middle,&upper}) total += verify(*block);
    std::cout << "All " << total << " pair tests passed.\n";
}
