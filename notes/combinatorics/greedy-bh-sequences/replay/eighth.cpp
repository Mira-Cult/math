// Exact checks for EIGHTH.md. Build with assertions enabled.
#ifdef NDEBUG
#error "Compile with assertions enabled"
#endif

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <vector>

using I = std::int64_t;
using V = std::array<I, 6>;

struct Data {
    I alpha;
    V x;         // Sixth-term slopes, extended by zero
    I b;
    V seventh;   // Seventh-term numerators (Y,U) with denominator b
    V y;         // Eighth-term witness and top, with denominator 10
    I u;
};

constexpr Data cases[] = {
    {5, {1,23,7,6,16,0}, 5, {53,58,11,76,33,56}, {139,251,61,100,38,45}, 117},
    {5, {23,7,1,6,16,0}, 5, {58,11,53,76,33,56}, {251,61,139,100,38,45}, 117},
    {25, {7,23,1,6,16,0}, 5, {13,58,53,76,33,56}, {149,251,139,100,38,45}, 117},
    {25, {7,23,7,6,16,0}, 5, {13,58,11,76,33,56}, {149,251,61,100,38,45}, 117},
    {25, {24,18,6,8,16,0}, 2, {0,1,21,35,16,23}, {103,108,141,122,135,71}, 106}
};

struct Shift {
    I m;
    V q;

    I positive(const V& a) const {
        I s = 0;
        for (int i = 0; i < 6; ++i) s += std::max<I>(0, m * a[i] + q[i]);
        return s;
    }
    I negative(const V& a) const {
        I s = 0;
        for (int i = 0; i < 6; ++i) s += std::max<I>(0, -m * a[i] - q[i]);
        return s;
    }
};

I floor_div(I a, I b) {
    assert(b > 0);
    return a / b - (a % b < 0);
}

struct Grid {
    I H, top;       // Scaled budget and top coordinate
    V Q;            // Scaled upper corner
    std::array<V, 6> columns;
    std::vector<Shift> shifts;

    Grid(const Data& c, I D, I u) : H(30 * D), top(u) {
        assert(0 < D && D <= 320 && D % c.b == 0 && 0 < top && top < H);
        Q = {H, H, 15*D, 20*D, 16*D, (D/c.b)*c.seventh[5]};
        columns = {V{-H}, V{0,-H}, V{-15*D,15*D,-15*D},
                   V{-c.alpha*D,-5*D,-5*D,-20*D}, V{}, V{}};
        for (int j = 0; j < 6; ++j) {
            columns[4][j] = -D * c.x[j];
            columns[5][j] = -(D/c.b) * c.seventh[j];
        }
        for (I m : {1, 2}) enumerate(m, 5, V{});
    }

    // q = D*L*n. Columns i+1,...,5 have been used, the rest are zero.
    void enumerate(I m, int i, V q) {
        if (i < 0) {
            Shift s{m, q};
            if (s.positive(V{}) < H - m*top && s.negative(Q) < H)
                shifts.push_back(s);
            return;
        }
        assert(columns[i][i] == -Q[i]);
        I low = -floor_div(H - m*top - q[i], Q[i]);
        I high = floor_div(H + m*Q[i] + q[i], Q[i]);
        assert(low >= -4096 && high <= 4096);
        for (I n = low; n <= high; ++n) {
            V z = q;
            for (int j = 0; j <= i; ++j) z[j] += n * columns[i][j];
            enumerate(m, i-1, z);
        }
    }

    // Check a single feasible point at the stated minimum.
    void attain(const V& y) const {
        for (int i = 0; i < 6; ++i) assert(0 <= y[i] && y[i] <= Q[i]);
        assert(3 * top > H);
        for (const Shift& s : shifts)
            assert(s.positive(y) >= H - s.m*top || s.negative(y) >= H);
    }

    // Prove each grid point in [lo,hi] violates some constraint.
    // For EXACT_EIGHTH.md, index > 0 reports the surviving points instead.
    std::uint64_t cover(V lo, V hi, const std::vector<Shift>& options,
                        int index = 0) const {
        std::vector<Shift> next;
        next.reserve(std::min<std::size_t>(options.size(), 1000));
        for (const Shift& s : options) {
            I p = H - s.m*top;
            if (s.negative(hi) >= H || s.positive(lo) >= p) continue;
            if (s.negative(lo) < H && s.positive(hi) < p) return 1;
            next.push_back(s);
        }
        int j = 0;
        for (int i = 1; i < 6; ++i)
            if (hi[i]-lo[i] > hi[j]-lo[j]) j = i;
        if (lo[j] == hi[j]) {
            assert(index > 0);  // Uncovered singletons fail the exclusion test.
            std::cout << index << ' ' << H/30;
            for (I a : lo) std::cout << ' ' << a;
            std::cout << ' ' << top << '\n';
            return 1;
        }
        I mid = (lo[j] + hi[j]) / 2;
        V end = hi;
        end[j] = mid;
        auto left = cover(lo, end, next, index);
        lo[j] = mid + 1;
        return 1 + left + cover(lo, hi, next, index);
    }
};

int main(int argc, char** argv) {
    int index = 0;
    if (argc == 2 && std::string_view(argv[1]) == "--points") {
        for (const Data& c : cases) {
            ++index;
            for (I j = 8; j <= 14; ++j) {
                I D = (c.b == 2 ? 20 : 10) * j;
                Grid g(c, D, c.u*D/10);
                g.cover(V{}, g.Q, g.shifts, index);
            }
        }
        return 0;
    }
    assert(argc == 1);
    for (const Data& c : cases) {
        Grid(c, 10, c.u).attain(c.y);
        std::uint64_t nodes = 0;
        for (I j = 17; j <= 32; ++j) {
            I D = 2 * c.b * j;
            Grid g(c, D, (c.u*D - 1) / 10);
            nodes += g.cover(V{}, g.Q, g.shifts);
        }
        std::cout << ++index << "  " << nodes << " nodes\n";
    }
    std::cout << "Five attained minima and all 80 grid exclusions checked\n";
}
