// Integer verification of the conditional-resampling entropy inequality.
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
// Grid, knots, entropy endpoints and coefficients use the common denominator 10^8.
constexpr Integer grid[] = {
    0, 10, 200, 1500, 6000, 18000, 40000, 80000,
    145000, 250000, 400000, 630000, 950000, 1400000, 2050000, 2653494,
    3806023, 5156363, 6698730, 8426519, 10332333, 12408010, 14644661, 17032709,
    19561929, 22221488, 25000000, 27885565, 30865828, 33928027, 37059048, 40245484,
    43473690, 46729844, 50000000, 53270156, 56526310, 59754516, 62940952, 66071973,
    69134172, 72114435, 75000000, 77778512, 80438071, 82967291, 85355339, 87591990,
    89667667, 91573481, 93301270, 94843637, 96193977, 97346506, 97950000, 98600000,
    99050000, 99370000, 99600000, 99750000, 99855000, 99920000, 99960000, 99982000,
    99994000, 99998500, 99999800, 99999990, 100000000,
};
constexpr Integer knots[] = {
    17032709, 43473690, 69134172, 80438071, 91573481, 96193977, 98600000, 99370000, 99855000, 99960000, 99994000
};
constexpr size_t count = std::size(knots);
struct Plane { Integer left, right, coefficient[6 + count]; };
constexpr Plane planes[] = {
    {600000, 1000000, {-446060, 439927, -440110, -71736, 223205515, -1200000000,
        -6793513, 1432375, 0, 0, 0, 17411628, 29770024, 33412583, -389451897, 0, -206466508}},
    {1000000, 1500000, {-654811, 648763, -649029, 13035791, 202443824, -889730857,
        43507351, 38085024, 0, 12327658, 37506966, 24401206, 76067358, -14698274, -423714750, -39573220, 69123606}},
    {1500000, 2200000, {-1088137, 1081225, -1080920, 559229, 224575411, -615703997,
        -17928820, 4150011, 0, 0, 0, 27326969, 20765343, -157912696, -305461453, -63326998, -35818180}},
    {2200000, 3500000, {-1682598, 1675628, -1675693, 2882520, 222120290, -453742345,
        -15159809, 5697863, 0, 2118404, 0, 43533857, 12935922, -364943505, 0, -141171887, -28028821}},
    {3500000, 6000000, {-3037926, 3030617, -3030744, 5735678, 219267132, -295791469,
        -32932223, 12662968, 1136283, 0, 35724970, 20880310, -249437764, -103517864, -65732902, -44709238, -36277616}},
    {6000000, 10000000, {-5800570, 5705712, -5616888, 28939524, 184132434, -198650544,
        55994525, 34161395, 45057978, 7364104, 91548749, -142094328, -82719464, -12950905, -6039942, -351160793, 0}},
    {10000000, 16000000, {-8632545, 8625539, -8624796, 35060770, 170419698, -105199592,
        89858988, 83850009, 0, 105935004, -73868938, -92228795, -9764741, 0, 0, 78771477, 11059351}},
    {16000000, 24000000, {-12305068, 10496373, -8693887, 40031932, 168440230, -87217957,
        146130983, 0, 74894436, 0, -80245768, -71318534, -8560382, 0, 0, 22019970, 0}},
    {24000000, 34000000, {-16775741, 16769516, -16769319, 51828316, 138542704, -35905186,
        193600649, 152581492, 0, -62368487, 0, 13629013, 0, 102082413, 101426786, 108126987, 99994633}},
    {34000000, 46000000, {-17885268, 17879173, -17879102, 50551914, 137056923, -22206308,
        242074754, 135988751, -81766422, -13862501, 13971548, 26221606, 54193966, 107375396, 0, 0, 317595156}},
    {46000000, 55000000, {-17381088, 9355012, -2512066, 34248828, 173615490, -29355547,
        310008311, -84006406, -27129397, -77721110, 0, 0, 0, 0, 0, 0, 0}},
    {55000000, 60000000, {-17378581, 7469125, 939015, 39109488, 166032096, -27275676,
        392767559, -97043800, -58289815, -26196285, -2057860, 0, 0, 0, 0, 0, 0}},
    {60000000, 64000000, {-17297020, 4068555, 8692095, 44768210, 157343603, -25528669,
        459008693, -103489104, -76983831, -779214, 0, 0, 0, 0, 0, 0, 0}},
    {64000000, 67000000, {-16829306, 16823155, -16823007, 39116944, 147982884, -6245095,
        359789168, -51114603, -56319648, 0, 34168642, 47611905, 0, 161915006, 0, 0, 0}},
};

constexpr Integer q0 = 60800000;
constexpr Integer low = 600000;
constexpr Integer high = 67000000;
constexpr size_t plane_count = std::size(planes);

Interval potential(const Plane& plane, Integer x) {
    Interval sum = zero;
    for (size_t j = 0; j < count; ++j) {
        Interval triangle = fraction(min(x, knots[j])) - fraction(x) * fraction(knots[j]);
        sum = sum + triangle * fraction(plane.coefficient[6 + j]);
    }
    return sum;
}

Interval target(const Plane& plane, Integer a, Integer b) {
    auto c = plane.coefficient;
    Interval x = fraction(a), y = fraction(b), h = entropy(a), k = entropy(b);
    return fraction(c[0]) + fraction(c[1]) * (x + y) + fraction(c[2]) * x * y
        + fraction(c[3]) * (h + k) + fraction(c[4]) * (x * k + y * h)
        + fraction(c[5]) * h * k + potential(plane, a) * (y - fraction(q0))
        + potential(plane, b) * (x - fraction(q0));
}

void check_scalar_conditions() {
    require(grid[0] == 0 && grid[std::size(grid)-1] == denominator, "grid endpoints");
    for (size_t i = 1; i < std::size(grid); ++i)
        require(grid[i-1] < grid[i], "strict grid order");
    for (Integer k : knots)
        require(k > 0 && k < denominator && std::binary_search(std::begin(grid), std::end(grid), k),
                "knot on grid");
    require(entropy(q0).hi < fraction(high).lo, "entropy cap");
    Interval q = fraction(q0);
    Integer previous = low;
    Integer margin = scale;
    for (const Plane& plane : planes) {
        auto c = plane.coefficient;
        require(previous == plane.left && plane.right > previous, "entropy range coverage");
        previous = plane.right;
        require(c[5] <= 0 && c[4] >= 0 && c[3] + c[4] <= 3 * denominator,
                "separate concavity");
        for (Interval end : {q, one})
            require((2 * fraction(c[1]) + (q + end) * fraction(c[2])).lo >= 0,
                    "mean correction");
        for (Integer k : knots)
            require((potential(plane, k) + fraction(c[4]) * entropy(k)).lo >= 0,
                    "knot correction");
        for (Integer endpoint : {plane.left, plane.right}) {
            Interval e = fraction(endpoint);
            Interval slack = fraction(c[0]) + 2 * fraction(c[1]) * q + fraction(c[2]) * q * q
                + 2 * (fraction(c[3]) + fraction(c[4]) * q) * e
                + fraction(c[5]) * e * e - (5 * e) / 2;
            margin = min(margin, slack.lo);
        }
    }
    require(previous == high, "entropy upper endpoint");
    require(margin > fraction(1, 10000).hi, "scalar margin");
}

// Proposals for the four positive weights. No algebraic property of these
// formulas is assumed. The only trusted data are the checked integers.
using Weights = array<Integer, 4>;
using Guess = array<double, 4>;

Integer propose(double x, Integer a, Integer b) {
    require(std::isfinite(x) && x >= -1 && x <= 10, "finite proposal");
    return std::clamp(static_cast<Integer>(x * scale), a, b);
}

double center(Integer lower, Integer upper) {
    auto angle = [](Integer x) { return std::asin(std::sqrt(double(x) / denominator)); };
    double s = std::sin((angle(lower) + angle(upper)) / 2);
    return s * s;
}

Weights weights(double x, double y) {
    double g = x * y, w = 1 - g;
    Guess r{0, x * (1 - y) / w, y * (1 - x) / w, (1 - x) * (1 - y) / w};
    double v0 = 0, v = 0;
    Guess b{};
    for (int i : {1, 2}) for (int j : {1, 2}) {
        double p = g + w * r[i] * r[j];
        v0 -= std::log(p) / 4;
        v -= std::log1p(-p) / 4;
        b[i] += r[j] * (std::log1p(-p) - std::log(p)) / 4;
    }
    Weights z{propose(std::sqrt(g) * std::exp(v0 / 3), 10, 2 * scale)};
    for (int i = 1; i <= 3; ++i)
        z[i] = propose(std::sqrt(w) * r[i] * std::exp((v + b[i]) / 3), 10, 2 * scale);
    return z;
}

struct Cell {
    Weights z;
    array<Integer, plane_count> cap;
};

Interval score(Weights z, Integer a, Integer b) {
    Interval x = fraction(a), y = fraction(b);
    return 3 * (entropy(a) + entropy(b) + x * y * log_exact(z[0])
        + x * (one - y) * log_exact(z[1]) + (one - x) * y * log_exact(z[2])
        + (one - x) * (one - y) * log_exact(z[3]));
}

Cell cell(int i, int j) {
    Cell result{};
    result.z = weights(center(grid[i], grid[i+1]), center(grid[j], grid[j+1]));
    for (auto z : result.z) require(z > 0 && z <= 2 * scale, "cell weight range");
    for (size_t k = 0; k < plane_count; ++k) {
        Integer d = 1000 * scale;
        for (int ia : {i, i+1}) for (int ib : {j, j+1}) {
            Integer a = grid[ia], b = grid[ib];
            d = min(d, (score(result.z, a, b) - target(planes[k], a, b)).lo);
        }
        double t = std::min(1.3, double(d) / (3 * scale) - 1.e-7);
        Integer cap = propose(std::exp(t), 1, 4 * scale);
        require(3 * log_exact(cap).hi <= d, "cell corner comparison");
        result.cap[k] = cap;
    }
    return result;
}

// Upward rounding for nonnegative quantities. A checked cubic argument is
// at most 4*scale, so its cube is at most 2^126.
Integer product(Integer a, Integer b) {
    return up(Wide(a) * b, scale);
}
Wide cube(Integer a) {
    require(0 <= a && a <= 4 * scale, "cube argument");
    return Wide(a) * a * a;
}
Integer root3(Integer a) {
    require(0 <= a && a <= 16 * scale, "cube root input");
    Wide wanted = Wide(a) * scale * scale;
    Integer c = propose(std::cbrt(double(a) / scale), 0, 4 * scale);
    while (cube(c) < wanted) ++c;
    return c;
}
Integer root6(Integer a) {
    require(0 < a && a <= scale, "sixth root input");
    Integer c = root3(a);
    Integer s = propose(std::sqrt(double(c) / scale), 0, 2 * scale);
    while (Wide(s) * s < Wide(c) * scale) ++s;
    return s;
}

struct Terms {
    Integer all, none;
    Weights single;
};

Terms coefficients(Weights z, Weights w) {
    Integer b = product(z[3], w[1]+w[2]+w[3]) + product(w[3], z[1]+z[2]);
    return {product(z[0], w[0]), b, {
        product(z[1], w[1]), product(z[1], w[2]),
        product(z[2], w[1]), product(z[2], w[2])}};
}

// Seek a good interior reference vector for weighted AM-GM and Hölder.
// It need not solve the optimization problem.
Weights reference(const Terms& t) {
    Guess p{.5,.5,.5,.5}, yes{}, no{}, extra{};
    for (int iter = 0; iter < 48; ++iter) {
        double a = double(t.all), b = 1;
        for (int i = 0; i < 4; ++i) {
            yes[i] = std::pow(p[i], 1.0/6);
            no[i] = std::pow(1-p[i], 1.0/6);
            a *= yes[i];
            b *= no[i];
        }
        double total = a + b * t.none;
        for (int i = 0; i < 4; ++i) {
            extra[i] = t.single[i] * yes[i] * (b / no[i]);
            total += extra[i];
        }
        double change = 0;
        for (int i = 0; i < 4; ++i) {
            double r = std::clamp((a + extra[i]) / total, 1.e-10, 1 - 1.e-10);
            change = max(change, std::abs(r - p[i]));
            p[i] = r;
        }
        if (change < 1.e-9) break;
    }
    Weights result{};
    for (int i = 0; i < 4; ++i)
        result[i] = propose(p[i], 512, scale - 512);
    return result;
}

// Upper bound on the maximum of the six-term sum. At reference p the
// i-th marginal totals of terms choosing p_i and 1-p_i are D and E.
// Average the four bounds (D^3/p_i^2 + E^3/(1-p_i)^2)^(1/3).
Integer norm_bound(const Terms& t) {
    Weights p = reference(t), yes{}, no{};
    Integer a = t.all, b = t.none;
    for (int i = 0; i < 4; ++i) {
        require(0 < p[i] && p[i] < scale, "interior reference");
        yes[i] = root6(p[i]);
        no[i] = root6(scale - p[i]);
        a = product(a, yes[i]);
        b = product(b, no[i]);
    }
    Integer total = a + b;
    Weights extra{};
    for (int i = 0; i < 4; ++i) {
        Integer s = t.single[i];
        for (int j = 0; j < 4; ++j)
            s = product(s, i == j ? yes[j] : no[j]);
        extra[i] = s;
        total += s;
    }
    Integer bound = 0;
    for (int i = 0; i < 4; ++i) {
        Integer d = a + extra[i], e = total - d;
        Integer y = p[i], n = scale - p[i];
        Integer term = up(cube(d), Wide(y) * y) + up(cube(e), Wide(n) * n);
        bound += root3(term);
    }
    return up(bound, 4);
}
} // namespace

int main() {
    check_scalar_conditions();
    std::vector<Cell> cells;
    for (int i = 0; i+1 < int(std::size(grid)); ++i)
        for (int j = 0; j <= i; ++j)
            cells.push_back(cell(i,j));

    std::size_t checks = 0;
    Integer minimum = scale;
    for (size_t i = 0; i < cells.size(); ++i) {
        for (size_t j = 0; j <= i; ++j) {
            const Cell& a = cells[i];
            const Cell& b = cells[j];
            Wide cap = Wide(16) * scale * scale;
            for (size_t k = 0; k < plane_count; ++k)
                cap = min(cap, Wide(a.cap[k]) * b.cap[k]);
            Integer margin = down(cap, scale) - norm_bound(coefficients(a.z, b.z));
            if (margin < 0)
                std::cerr << "pair " << i << ' ' << j << " deficit " << -margin << '\n';
            require(margin >= 0, "four-orientation inequality");
            minimum = min(minimum, margin);
            ++checks;
        }
    }
    std::cout << "Verified " << plane_count << " entropy intervals, "
              << cells.size() << " cells, " << checks << " cell pairs.\n"
              << "Minimum pair slack in units of 2^(-40): " << minimum << '\n';
}
