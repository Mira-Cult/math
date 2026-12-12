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
        0, 10, 2500, 80000, 500000, 1700000, 3300000, 6000000,
        10000000, 15000000, 20000000, 26000000, 32000000, 38000000, 44000000, 49000000,
        53000000, 55000000, 56666667, 58333333, 60000000, 61666667, 63333333, 65000000,
        66666667, 68333333, 70000000, 71250000, 72500000, 73750000, 75000000, 76250000,
        77500000, 78750000, 80000000, 81250000, 82500000, 83750000, 85000000, 86250000,
        87500000, 88750000, 90000000, 92000000, 94000000, 96000000, 97500000, 98500000,
        99300000, 99800000, 99980000, 99999000, 99999990, 100000000
    }, {
        15000000, 38000000, 53000000, 56666667, 60000000, 61666667, 63333333, 65000000,
        68333333, 70000000, 72500000, 75000000, 78750000, 80000000, 82500000, 83750000,
        85000000, 86250000, 90000000, 94000000, 96000000, 98500000, 99800000, 99980000,
        99999000
    }, {
        {35000000, 36000000, {
            -21025213, 20914046, -20913363, 9846565, 150153410, -27573190, -5498071, -13539416,
            -23225655, -23075540, -23983942, -24021870, -24067400, -24070102, -23809072, -23809210,
            -24211354, -24131117, -24028468, -24172138, -23569735, -23137982, -22655709, -21476906,
            -17942377, -12740777, -9202915, -4060632, -561892, -74692, -5640, 19634461,
            806617, -9797556, -11114928, -9017557, -9377013, -9571085, -9603028, -7855325,
            -7241979, -7545891, -6515073, -4201389, -2940550, -1573214, -928257, -236494,
            -563055, -183209, 736428, 508686, 1155909, 698111, 82514, 4952
        }},
        {36000000, 37000000, {
            -21051344, 20940280, -20939601, 9205670, 150794305, -26113654, -5479364, -15307736,
            -23947442, -24162319, -24651884, -24686191, -24719047, -24685634, -24685732, -24711636,
            -24733276, -24607834, -24670746, -24836558, -24095688, -23625393, -22729864, -21949297,
            -18076562, -12971762, -9269912, -4010144, -606566, -98351, -5751, 19190111,
            -2722891, -9594527, -9190315, -8706512, -9073854, -9278280, -9616883, -8678964,
            -8353333, -7592535, -6558637, -3958514, -2663095, -1494477, -893976, -853029,
            -486021, -577611, 710594, 99879, 463136, 347750, 79864, 4776
        }},
        {37000000, 38000000, {
            -21324155, 21216214, -21215588, 8846060, 151153915, -25032747, -5948696, -15764396,
            -23778037, -24567812, -24668170, -24796782, -24940532, -25047735, -25338582, -25396705,
            -25132668, -25112543, -25400291, -25430163, -24711359, -24228219, -23037472, -22086394,
            -18285399, -13060999, -9437089, -4014768, -630726, -76593, -5830, 19030801,
            -3279392, -7413853, -9223126, -10447588, -10269894, -9982151, -9659448, -8112204,
            -7595890, -7518987, -6303571, -3347339, -2278105, -1049925, -457553, -854342,
            -735776, -660813, 465212, 606413, 371214, 357431, 40454, 4644
        }},
        {38000000, 40000000, {
            -22391301, 22310242, -22309500, 8909855, 151090120, -24135543, -6339735, -16865095,
            -24903152, -25617054, -25779293, -25441672, -25811107, -26036914, -26751649, -25828375,
            -25888354, -26530055, -26881071, -26516840, -25647309, -24429936, -23440420, -22363297,
            -18451098, -13096187, -9478546, -4188072, -579216, -76750, -5840, 16292138,
            -2951130, -8166658, -7252376, -7969574, -9732830, -8425324, -7639923, -6264670,
            -7700399, -6669382, -4458711, -1460133, -1003444, 0, -506498, -538513,
            -596616, -564636, 445156, 661561, 1760408, 257581, 76158, 4531
        }},
        {40000000, 42000000, {
            -23290209, 23196563, -23193517, 8702359, 151297616, -22755259, -4658505, -17409596,
            -25054648, -25675341, -26960546, -26144168, -26333461, -30824575, -29723624, -27509434,
            -27702019, -28813561, -28273473, -27659433, -26076219, -24948706, -24300598, -22924717,
            -18856852, -12839793, -9477328, -3984687, -679152, -77106, -5899, 10501834,
            -3637027, -10232550, -9612279, -6673422, -9410702, -9003806, -2373518, -3226005,
            -5752384, -4640193, -1798727, -113179, 0, 8518, -309720, 180562,
            -79655, 39737, 153779, 329340, 207433, 386362, 36899, 4360
        }},
        {42000000, 44000000, {
            -23455092, 23385295, -23385090, 7662646, 152337329, -20727281, -10045302, -18618084,
            -25825337, -26556147, -26754383, -26970734, -28101665, -28450042, -29078467, -29540611,
            -29676377, -29471664, -29490930, -28430152, -26694166, -26033159, -24395344, -23486536,
            -19340711, -13321258, -9662610, -4289078, -602341, -79274, -6131, 18897738,
            -4411504, -10545707, -9549501, -9962352, -9587454, -7345802, -6664904, -5289818,
            -4407015, -3241146, -2250269, 254590, -209181, -233293, 72268, -764328,
            -226741, -619895, -467855, -216577, 1305643, 210212, 33066, 4117
        }},
    }
};
const Block middle{
    {
        0, 10, 2500, 80000, 500000, 1700000, 3300000, 6000000,
        10000000, 15000000, 20000000, 26000000, 32000000, 38000000, 44000000, 49000000,
        53000000, 55000000, 56000000, 57000000, 58000000, 59000000, 60000000, 60750000,
        61500000, 62250000, 63000000, 63750000, 64500000, 65250000, 66000000, 66750000,
        67500000, 68250000, 69000000, 69750000, 70500000, 71250000, 72000000, 72750000,
        73500000, 74250000, 75000000, 75750000, 76500000, 77250000, 78000000, 78750000,
        79500000, 80250000, 81000000, 82000000, 84000000, 86000000, 88000000, 90000000,
        92000000, 94000000, 96000000, 97500000, 98500000, 99300000, 99800000, 99980000,
        99999000, 99999990, 100000000
    }, {
        15000000, 38000000, 53000000, 56000000, 60000000, 61500000, 63000000, 65250000,
        68250000, 70500000, 72000000, 75000000, 78000000, 82000000, 86000000, 90000000,
        94000000, 96000000, 98500000, 99800000, 99980000, 99999000
    }, {
        {44000000, 46000000, {
            -26859782, 26817149, -26816186, 9581375, 150418600, -21515870, -6038024, -22192087,
            -26409454, -27113214, -28395111, -29334502, -30022180, -30377954, -30152930, -30444982,
            -30825929, -31003049, -29952204, -26878117, -23559465, -18557818, -12273005, -8800168,
            -3730007, -551787, -67820, -5005, 11290037, -10033514, -8557251, -8793972,
            -7179540, -5386722, -4893121, -4100511, -3693610, -2566960, -1422474, 448730,
            1192775, 1196183, 1854121, 1522257, 1124827, 882659, 621264, 355378,
            71037, 4196
        }},
        {46000000, 48000000, {
            -27058896, 26992983, -26990376, 8823513, 151176462, -19953699, -4554281, -17823093,
            -27727580, -27887851, -29302598, -29317272, -34355284, -30370152, -31049360, -31698992,
            -32752569, -31689667, -30367351, -27221608, -23730131, -19119912, -12658754, -9033075,
            -3723182, -608023, -35430, -5197, 9400564, -1365799, -7822354, -8708236,
            -6678904, -6897302, -458520, -5090178, -3527140, -1963645, 0, 297978,
            725840, 742452, 1211143, 1462417, 1497311, 852381, 448885, 382966,
            68216, 4009
        }},
        {48000000, 50000000, {
            -27194821, 27116920, -27115968, 8033647, 151966328, -18492862, -5943719, -29989386,
            -30699684, -31158908, -31422095, -31703654, -31927046, -32005808, -32906235, -33433934,
            -33589395, -32716511, -30885137, -27741600, -24711539, -19734614, -12622641, -9165041,
            -3784267, -623981, -70822, -5323, 10585588, -2165137, -4347106, -5137353,
            -5300298, -4821188, -4480383, -4029278, -2223163, -833754, 0, 580938,
            518401, 541714, 2239902, 3048451, 698123, 697975, 376674, 353045,
            65593, 3834
        }},
        {50000000, 52000000, {
            -27299601, 27209094, -27201690, 7269626, 152730349, -17166921, -3436827, -24618164,
            -29052551, -29709193, -31256809, -34204367, -34382127, -34394156, -34714256, -34912700,
            -34337965, -33010631, -31303184, -28286807, -24171304, -19438130, -12950483, -9341550,
            -3876656, -627149, -72555, -5517, 7748025, -8986593, -7964500, -8181423,
            -6359435, -2728285, -2525032, -2144964, -1041083, -53541, -70740, -7903,
            139211, 450884, 392547, 969016, 1154088, 1309798, 347919, 553132,
            63222, 3675
        }},
        {52000000, 53000000, {
            -27287112, 27210039, -27209210, 6587702, 153412273, -16155578, -5896565, -24986660,
            -29224800, -30081105, -34079676, -32404285, -34857725, -33683804, -35950310, -35523108,
            -34789866, -33279324, -31802912, -28364443, -24403439, -19478856, -12941231, -9494519,
            -4012560, -578479, -73590, -5641, 11264727, -8635690, -8497376, -8477428,
            -3483102, -5722093, -2775799, -3727095, -416206, -131072, -309656, -415763,
            53673, -122922, -3045, 362935, 369790, 1437990, 444611, 186788,
            61433, 3556
        }},
        {53000000, 54000000, {
            -27238354, 27162284, -27155008, 6141021, 153858954, -15518803, -2394658, -27799065,
            -34039304, -34861983, -32181232, -32682141, -36675185, -34426963, -36503997, -35644503,
            -35014999, -33586922, -31818466, -28742278, -24874643, -19575897, -13041096, -9478003,
            -3930699, -658966, -74832, -5764, 8143767, -2131218, -2713851, -2794652,
            -6469931, -5837167, -1152440, -3348966, -294991, -481622, -531798, -521675,
            -398811, -87110, 563313, 98526, 278308, 376566, 224843, 292230,
            29284, 3480
        }},
        {54000000, 55000000, {
            -27221579, 27161182, -27160423, 5699229, 154300746, -14908992, -5238690, -27013904,
            -30966445, -31948600, -36483839, -36345175, -37305069, -36855017, -36640532, -36204672,
            -35787841, -33917929, -32263520, -29040939, -25195442, -20880465, -1712892, -9951491,
            -3943487, -680450, -75270, -5812, 12129725, 7331947, -7365760, -7116239,
            -1834516, -2009915, -1039908, -1148723, -630492, -337426, -78832, -551868,
            -384687, 107908, 570367, 1807227, 12641902, 3147845, 212392, 269478,
            59238, 3409
        }},
        {55000000, 56000000, {
            -27190730, 27146056, -27146041, 5253683, 154746292, -14318445, -9551984, -30484741,
            -34115681, -34442332, -34714503, -35397927, -35861281, -36820897, -37143354, -36427007,
            -36117968, -35891198, -32087085, -29772162, -30503846, -19682689, -24420538, -10378043,
            -3996736, -686130, -76051, -5890, 17379803, -3111246, -4399911, -4912218,
            -4569597, -3719154, -3079399, -1667962, -568614, -555396, -166807, 1111393,
            -978970, 293745, 6122473, -291761, 12534599, 5075704, 167076, 516068,
            58203, 3339
        }},
        {56000000, 57000000, {
            -27219330, 27189835, -27189817, 8627966, 148854201, -13790544, -3022633, -22839070,
            -27060517, -27746263, -32986757, -30464851, -33395912, -33696748, -33555960, -32680831,
            -32110816, -30793546, -29213775, -26138627, -22750874, -18195377, -11892823, -8609692,
            -3538123, -563196, -65887, -4645, 14464143, 9725122, -7681817, -7863105,
            -2350720, -4957306, -1743158, -1124816, -653388, -920074, -969751, -974430,
            -811493, -758235, -156911, 688401, 52494, 178933, 141652, 258709,
            604349, 2521022
        }},
    }
};
const Block upper{
    {
        0, 10, 2500, 80000, 500000, 1700000, 3300000, 6000000,
        10000000, 15000000, 20000000, 26000000, 32000000, 38000000, 44000000, 49000000,
        53000000, 55000000, 56000000, 57000000, 57500000, 58000000, 58500000, 59000000,
        59500000, 60000000, 60500000, 61000000, 61500000, 62000000, 62500000, 63000000,
        63500000, 64000000, 64500000, 65000000, 65500000, 66000000, 66500000, 67000000,
        67500000, 68000000, 68500000, 69000000, 69500000, 70000000, 71000000, 72900000,
        74800000, 76700000, 78600000, 80500000, 82400000, 84300000, 86200000, 88100000,
        90000000, 92000000, 94000000, 96000000, 97500000, 98500000, 99300000, 99800000,
        99980000, 99999000, 99999990, 100000000
    }, {
        15000000, 38000000, 53000000, 56000000, 60000000, 61500000, 63000000, 65000000,
        68000000, 70000000, 72900000, 76700000, 78600000, 80500000, 82400000, 84300000,
        86200000, 90000000, 94000000, 96000000, 98500000, 99800000, 99980000, 99999000
    }, {
        {57000000, 58000000, {
            -28739909, 28701425, -38917442, 21520731, 138479244, -25164910, -2203144, -13871864,
            -17015878, -16660853, -18585989, -19400814, -20561572, -21482314, -21558729, -20786815,
            -19794353, -18042211, -17065368, -16012435, -15119136, -13784545, -12463954, -9176372,
            -2752062, -4137474, 2276634, 4747937, 947294, 71115, 28961235, -8342179,
            -8238152, -8333013, -5403925, -4145971, -2345402, -966278, 0, -310794,
            -785344, -1491391, -2018691, -2364242, -2517889, -2967151, -3351194, -3955966,
            -1031506, -2287771, -2206985, -5071735, -992624, 4534
        }},
        {58000000, 59000000, {
            -28870080, 28845520, -40697944, 23446326, 136553649, -26054678, 2209968, -12208734,
            -15035415, -15206057, -16826186, -18130386, -18885932, -19952356, -19617258, -18606100,
            -17597366, -16038650, -15082713, -14081413, -13058420, -12020614, -10716746, -7731246,
            -3275882, -605723, -2866828, 4406090, 913109, 69405, 27933506, -7912205,
            -7967558, -7537229, -4999998, -3222620, -2068193, -475375, 0, -669021,
            -1024912, -1925362, -2355125, -2721983, -3229443, -3281783, -3699450, -4223140,
            -5124747, -5297228, 1044562, -1199751, 76904, 4626
        }},
        {59000000, 60000000, {
            -29047783, 29035807, -29035804, 26116329, 119786093, -13223905, 10571002, -12213939,
            -13946093, -17725637, -13554824, -14492376, -17970692, -17011799, -16403025, -16156666,
            -15809577, -15534822, -15102721, -14655000, -14338627, -12480397, -12966470, -9378044,
            -6488455, -4665874, -2537236, -205829, -40840, -2335, 24479119, -3558091,
            -5423491, -1878864, -5314240, -3940695, -138446, -632999, -516736, -499428,
            -236730, 197656, 401944, 695051, 1147523, -1030794, 1978453, -1339886,
            -842726, -422600, 9631669, 154811, 11868844, 11943978
        }},
        {60000000, 61000000, {
            -29079084, 29075193, -29075187, 32008331, 109727711, -12785546, 9652098, -7092093,
            -7901944, -7772709, -7335105, -8887993, -10692779, -11240822, -10122229, -9977100,
            -10551850, -9572525, -10204960, -8915054, -9941762, -16683717, -7631524, -6851867,
            -21170077, -4220328, -982465, -340549, -463292, -1248, 33423628, -2750098,
            -5183032, -5122430, -4860853, -2963040, -941936, -58328, -629456, -678963,
            249666, -717403, 763914, -854051, 1541256, 7423602, -1185357, 636106,
            16044003, 7425673, -6176, 12832228, 13517396, 13221569
        }},
        {61000000, 62000000, {
            -29172651, 29170936, -29170928, 35811898, 103203729, -12408060, 20313388, -3144730,
            -4405647, -4311517, -3954554, -5551647, -7525956, -7245023, -6161343, -7026607,
            -6588353, -7225550, -11481915, -5499491, -8918309, -11817795, -5197127, -5958425,
            -6736677, -24059114, -344260, -4790901, -906590, -21580, 29866842, -2793509,
            -4329423, -4128476, -4006661, -2106652, 0, 0, -592689, 288882,
            -232564, 1157339, 7045870, -1143412, 3710485, 5209345, -1077505, 3741109,
            8931138, 21359095, -147193, 17191635, 15246394, 14661069
        }},
        {62000000, 63000000, {
            -29227428, 29221868, -52230088, 37150965, 122849010, -33180075, 15465678, 1907841,
            -7141148, -7018431, -4518845, -5756169, -6358399, -6088109, -4784764, -4617972,
            -5334679, -2540117, -1223115, -578194, -85373, 790971, 1580364, 3437654,
            5966452, 7826666, 10545440, 5327725, 105273, 29014, 40055478, -6899670,
            -183825, -287616, -2007696, -491971, 265055, 252334, -423739, -608382,
            0, -2672007, -4217760, -4771477, -5244466, -6033218, -6662572, -7796806,
            -8321045, -9351529, -9942808, -2916568, 87725, 5380
        }},
        {63000000, 64000000, {
            -29285523, 29274156, -60044646, 47330626, 112669349, -39085970, 26598477, 9029053,
            7839635, 9027009, 6456563, 4983830, 5074080, 5404656, 6632328, 7243829,
            7862713, 7989595, 7394600, 3987593, 4022058, 8365546, 8794726, 10026820,
            1606735, 18043287, 14918537, 5910805, 163580, 31929, 48318465, -2823045,
            -3095374, -4413274, -1577367, 37683, 6583, -225440, -1156231, -2090775,
            -3250350, -3773099, -3210081, -1138383, -1717643, -4530617, -5122049, -6188696,
            -863957, -100193, -5676938, 789240, 96931, 6017
        }},
        {64000000, 65000000, {
            -29331268, 29317283, -29317269, 50699061, 77850428, -11366655, 43336450, 13433429,
            10916653, 9934001, 10194303, 8720555, 8645900, 8614225, 9036145, 9070432,
            8544710, 6930642, 6421955, 5211356, -21832, 25763145, 4048123, 750499,
            -699409, 19636295, -17444075, -4225868, 28138, 2172, 38529568, -732164,
            -2662479, -1642451, -1540791, 0, 117813, 145104, 5699, -680317,
            -742402, 82619, 122332, 1481459, 4504151, 48613651, 989827, 7023303,
            10601438, 12397770, 24411920, 19925227, 17517714, 17602967
        }},
        {65000000, 66000000, {
            -29516262, 29481699, -68983157, 69820005, 81988294, -44169493, 43922810, 37985935,
            29389435, 30038112, 29011939, 28475324, 27948945, 29790841, 26530542, 25328608,
            30748988, 25990436, 29915690, 29505386, 14356381, 36280274, 10704167, 54551953,
            707517, 23785299, 5626307, 5538508, 1026351, 75068, 72725507, 14757692,
            729727, 0, 813052, 1243216, 1748662, -99092, 1932655, 2309033,
            -4129708, -46813, -6672216, -7512309, 4827136, 40262618, 6192202, 30749256,
            12198031, -15112931, 12861532, 8992896, 8292147, 8198023
        }},
        {66000000, 66800000, {
            -29616483, 22272073, -29602808, 90957738, 32486107, -30748406, 78571566, 50459583,
            47850163, 47463250, 45675589, 44485044, 43399756, 42818707, 39663467, 35827143,
            40220622, 63101268, 35717651, 55834035, 28450418, 48566802, 21183186, 20517378,
            13291394, 9803655, -17345053, 1037618, 157807, 31640, 77166951, 1333299,
            0, 5454, 553555, 1205085, 1840740, 1893847, 2473202, 5892625,
            -1957999, 46048355, -3962888, 20955769, 965657, 55021598, -1007253, -2752041,
            1182365, 2926127, 17621208, 6199319, 6526818, 6575320
        }},
        {66800000, 67200000, {
            -29601359, 29530984, -80077356, 70877928, 89122047, -51137402, 70991943, 31318950,
            30222202, 31041152, 30664626, 30340911, 29732998, 31733319, 27256475, 27666415,
            33050044, 30340052, 30889622, 54056244, 29722865, 52889487, 28556108, 27770886,
            27152320, -1223453, 25806830, 7362577, 308758, 39188, 96021326, 2441222,
            760443, 0, 299545, 579028, 1302967, -1103902, 2641183, 1370549,
            -5032842, 48526702, -5412765, 17545175, -8308560, 10071095, -6534007, -7701883,
            -8582241, 7759160, -18647807, 916014, -148034, 7290
        }},
        {67200000, 67342000, {
            -29655978, 5762230, -29519884, 109047497, 50952478, -73684138, 102167591, 79399921,
            52080481, 52569699, 49630185, 48743253, 48160156, 47898221, 47122261, 75921311,
            45179934, 65889751, 39426593, 60463434, 34000276, 55037118, 28573959, 22610495,
            16925972, -18630248, -575523, -4821736, -909674, -21734, 74456561, 22926569,
            1459236, 0, 319131, 219417, 685998, 1320977, 2110890, 60296753,
            -6719822, 51873273, -12589730, 46290922, -14270838, 40027200, -16175970, -17766333,
            -26317442, -1261344, -13331549, -13649131, -15770547, -16313886
        }},
    }
};

constexpr Integer q0 = 59900000;
constexpr Integer low = 35000000;
constexpr Integer high = 67342000;
constexpr Integer transition = 57000000;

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
            require(coeff.hi <= fraction(16,10).lo, "separate concavity");
        }
        for (Integer endpoint : {plane.left, plane.right}) {
            Interval e = fraction(endpoint);
            Interval slack = fraction(c[0]) + 2 * fraction(c[1]) * q + fraction(c[2]) * q * q
                + 2 * (fraction(c[3]) + fraction(c[4]) * q) * e
                + fraction(c[5]) * e * e - (9 * e) / 5;
            require(slack.lo > fraction(1,1000000).hi, "scalar slack");
        }
    }
}

// Positive nominal weights and signal thresholds proposed using floating point.
// Their accuracy is immaterial because all later tests are integral.
using Weights = array<Integer,4>;
using Guess = array<double,4>;
struct Cell {
    Weights z;
    Integer signal, amplitude, feature;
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
    Integer amplitude = 0;
    if (signal) {
        double r = y < .05 ? x : std::sqrt(g);
        double rho = y < .05 ? .72-2.8*(r-.607) : .76-6.*(r-.607);
        if (y >= .05 && r > .638) rho = max(0., .56-16.*(r-.638));
        amplitude = static_cast<Integer>(std::round(8*std::clamp(rho,0.,.75)));
    }
    double strength = double(amplitude*amplitude)/64.;
    double gain = 1+strength*(1/mix-1);
    double v0 = 0, v = 0;
    Guess b{};
    for (int i : {1,2}) for (int j : {1,2}) {
        double p = g + w*r[i]*r[j]*gain;
        v0 -= std::log(p)/4;
        v -= std::log1p(-p)/4;
        b[i] += gain*r[j]*(std::log1p(-p)-std::log(p))/4;
    }
    Guess z{min(1.,std::sqrt(g)*std::exp(v0/1.6))};
    for (int i = 1; i <= 3; ++i) z[i] = std::sqrt(w)*r[i]*std::exp((v+b[i])/1.6);
    if (signal || block.planes.front().left == low) {
        double tweak = signal ? 2.08/(1.+strength) : 2.;
        double focus = std::clamp((1-x)/.08,0.,1.) * std::clamp(x/.3,0.,1.);
        z[3] *= std::exp((1.-tweak)*b[1]/1.6*max(0.,1.-y/.03)*focus);
        if (!signal) {
            double shift = .33*std::clamp((std::sqrt(g)-.75)*10.,0.,1.);
            z[0] *= std::exp(shift*max(0.,z[1]+z[2]+z[3]-1)*(1-g)*min(1.,g/.4));
        }
    } else {
        z[3] *= std::exp(.2*b[1]/1.6 * max(0.,1.-y/.03));
    }
    Cell result{};
    result.amplitude = amplitude;
    // The feature is measured in hundredths. Its sign can vary by cell.
    result.feature = block.planes.front().left == low
        ? (x < .033 ? -38 : g > .35 ? 6 : 0) : 0;
    for (int i = 0; i < 4; ++i) result.z[i] = propose(z[i], 1, 2*scale);
    result.signal = signal ? propose(mix, 1, scale-1) : 0;
    return result;
}

Interval score(Weights z, Integer a, Integer b) {
    Interval x = fraction(a), y = fraction(b);
    return (16 * (entropy(a) + entropy(b) + x*y*log_exact(z[0])
        + x*(one-y)*log_exact(z[1]) + (one-x)*y*log_exact(z[2])
        + (one-x)*(one-y)*log_exact(z[3]))) / 10;
}

Cell make_cell(const Block& block, size_t i, size_t j) {
    const auto& grid = block.grid;
    Cell cell = nominal(block, center(grid[i],grid[i+1]), center(grid[j],grid[j+1]));
    require(-100 <= cell.feature && cell.feature <= 100, "feature range");
    require(0 <= cell.amplitude && cell.amplitude <= 8, "signal amplitude");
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
// Multiply z*w by ((64-d)+d/p)/64. Before division all products
// are below 2^127 since z,w <= 2*scale.
Integer same(Integer z, Integer w, Integer p, Integer d) {
    Wide a = Wide(z)*w;
    Wide quotient = (a*scale+p-1)/p;
    require(quotient < (Wide(1)<<119), "overlap product range");
    return up((64-d)*a+d*quotient,64*scale);
}

// A mixed status under threshold x paired with an inactive one under y.
// The extra overlap is (x-y)_+ / (x*(1-y)) in probability units.
Integer different(Integer mixed_sum, Integer inactive, Integer x, Integer y, Integer d) {
    Integer a = up(Wide(mixed_sum)*inactive,scale);
    Integer extra = up(Wide(max(Integer(0),x-y))*scale*scale,Wide(x)*(scale-y));
    require(0 <= extra && extra <= scale, "mixed-inactive overlap");
    return up(Wide(a)*((64-d)*scale+d*extra),64*scale);
}

Terms coefficients(const Cell& left, const Cell& right) {
    const auto& z = left.z;
    const auto& w = right.z;
    Integer p = left.signal, q = right.signal;
    Integer d = left.amplitude * right.amplitude;
    Terms t{};
    t.all = up(Wide(z[0])*w[0],scale);
    if (p == 0) {
        t.none = up(Wide(z[3])*(w[1]+w[2]+w[3])+Wide(w[3])*(z[1]+z[2]),scale);
    } else {
        t.none = same(z[3],w[3],scale-min(p,q),d)
            + different(z[1]+z[2],w[3],p,q,d) + different(w[1]+w[2],z[3],q,p,d);
    }
    for (int i = 0; i < 4; ++i)
        t.single[i] = same(z[1+i/2],w[1+i%2],p == 0 ? scale : max(p,q),d);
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

// Upper bound for 16 log N using A and uncorrected B, C_i.
// Each B and C_i carries exp(product/10000), so the correction enters
// L_B only. It cancels from the proposal for the trial mass vector.
// max_{0<=t<=1} inf_{r,m} [ t L_A(r,m) + (1-t)L_B(r,m) - 4h(t) ].
// Any r>0 and positive simplex m can be used on each dyadic interval.
// The expression in brackets is convex in t, so endpoints suffice.
struct NormCheck {
    Terms terms;
    Integer bound, correction;
    Integer a, b;
    Weights c;

    NormCheck(Terms weights, Integer cap, Integer product)
        : terms(weights), bound(cap), correction(fraction(16*product,10000).hi),
          a(16*fast_log(terms.all).hi),
          b(16*fast_log(terms.none).hi) {
        for (int i = 0; i < 4; ++i) c[i] = 16*fast_log(terms.single[i]).hi;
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
                    * std::pow((r+m[i])/max(1.e-15,1-m[i]),5./16);
                sum += m[i];
            }
            for (double& x : m) x /= sum;
        }
        return m;
    }

    bool endpoint(Integer t, Integer left, Integer right) const {
        return Wide(t)*left + Wide(scale-t)*right
            <= Wide(scale)*(bound + 4*entropy_lower(t));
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
            best = max(best,c[i]-16*fast_log(mi).lo+5*(top-bottom.lo));
        }
        require(remaining > 0, "positive residual trial mass");
        Integer right = correction + common + max(best,b-16*fast_log(remaining).lo);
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
            NormCheck test(coefficients(a,b),10*bound,a.feature*b.feature);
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
