// Continuous box check for NINTH.md. Requires assertions enabled.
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
using V = std::array<I, 7>;

struct Data {
    I alpha;
    V sixth;            // Sixth slopes, extended by zeros
    I b;
    V seventh;          // Seventh numerators, denominator b
    I d;
    V eighth;           // Eighth numerators, denominator d
    I a;
    V y;                // Witness numerators with denominator a
    I u, gap_den, mmax;
};

constexpr Data cases[] = {
    {5, {1,23,7,6,16}, 5, {53,58,11,76,33,56}, 10, {139,251,61,100,40,43,117},
     100, {1322,2796,1357,33,1133,735,472}, 929, 22800, 3},
    {25, {24,18,6,8,16}, 2, {0,1,21,35,16,23}, 20, {211,221,282,244,265,142,212},
     360, {4696,9818,1930,3486,2193,1576,1981}, 4123, 27360, 2}
};

struct Shift {
    I m;
    V q;
    I positive(const V& x) const {
        I p = 0;
        for (int i = 0; i < 7; ++i) p += std::max<I>(0, m*x[i] + q[i]);
        return p;
    }
    I negative(const V& x) const {
        I p = 0;
        for (int i = 0; i < 7; ++i) p += std::max<I>(0, -m*x[i] - q[i]);
        return p;
    }
};

I floor_div(I a, I b) {
    assert(b > 0);
    return a / b - (a % b < 0);
}

struct Case {
    I H, T;
    V Q, left{}, right{};
    bool local;
    std::array<V, 7> cols;
    std::vector<Shift> shifts;

    Case(const Data& c, bool local) : local(local) {
        const I D = 512 * (local ? 1800 : c.gap_den);
        assert(D % c.a == 0 && D % c.b == 0 && D % c.d == 0);
        H = 30 * D;
        const I top = c.u * (D/c.a);
        T = top - (local ? 0 : 512);
        Q = {H, H, 15*D, 20*D, 16*D, (D/c.b)*c.seventh[5], (D/c.d)*c.eighth[6]};
        cols = {V{-H}, V{0,-H}, V{-15*D,15*D,-15*D},
                V{-c.alpha*D,-5*D,-5*D,-20*D}, V{}, V{}, V{}};
        V witness;
        for (int i = 0; i < 7; ++i) {
            cols[4][i] = -D * c.sixth[i];
            cols[5][i] = -(D/c.b) * c.seventh[i];
            cols[6][i] = -(D/c.d) * c.eighth[i];
            witness[i] = (D/c.a) * c.y[i];
            assert(0 <= witness[i] && witness[i] <= Q[i]);
        }
        if (local) {
            // A 1/200 neighborhood of the box spanned by the proposed endpoints.
            assert(D % 200 == 0);
            V end = witness;
            if (c.a == 100) {
                end[1] += D/50;
                end[3] += D/50;
                end[5] -= D/50;
            }
            for (int i = 0; i < 7; ++i) {
                left[i] = std::min(witness[i], end[i]) - D/200;
                right[i] = std::max(witness[i], end[i]) + D/200;
            }
        }
        // The list for T includes all possible violations at the witness.
        for (I m = 1; m <= c.mmax; ++m) enumerate(m, 6, V{});
        assert((c.mmax + 1) * top > H);
        for (const Shift& s : shifts)
            assert(s.positive(witness) >= H - s.m*top || s.negative(witness) >= H);
    }

    void enumerate(I m, int i, V q) {
        if (i < 0) {
            Shift s{m, q};
            if (s.positive(V{}) < H - m*T && s.negative(Q) < H)
                shifts.push_back(s);
            return;
        }
        assert(cols[i][i] == -Q[i]);
        I lo = -floor_div(H - m*T - q[i], Q[i]);
        I hi = floor_div(H + m*Q[i] + q[i], Q[i]);
        assert(lo >= -4096 && hi <= 4096);
        for (I n = lo; n <= hi; ++n) {
            V r = q;
            for (int j = 0; j <= i; ++j) r[j] += n * cols[i][j];
            enumerate(m, i-1, r);
        }
    }

    std::uint64_t cover(V lo, V hi, const std::vector<Shift>& options) const {
        if (local) {
            bool inside = true;
            for (int i = 0; i < 7; ++i)
                if (lo[i] < left[i] || hi[i] > right[i]) inside = false;
            if (inside) return 1;
        }
        std::vector<Shift> active;
        active.reserve(std::min<std::size_t>(options.size(), 1000));
        for (const Shift& s : options) {
            I p = H - s.m*T;
            if (s.negative(hi) >= H || s.positive(lo) >= p) continue;
            if (s.negative(lo) < H && s.positive(hi) < p) return 1;
            active.push_back(s);
        }
        int j = 0;
        for (int i = 1; i < 7; ++i)
            if (hi[i]-lo[i] > hi[j]-lo[j]) j = i;
        assert(hi[j]-lo[j] >= 2);
        I mid = (lo[j] + hi[j])/2;
        V end = hi;
        end[j] = mid;
        auto left = cover(lo, end, active);
        lo[j] = mid;  // Closed boxes share the cutting plane.
        return 1 + left + cover(lo, hi, active);
    }
};

int main(int argc, char** argv) {
    bool local = argc == 2 && std::string_view(argv[1]) == "--local";
    assert(local || argc == 1);
    if (local) std::cout << "Checking localization at both minima\n";
    for (const Data& c : cases) {
        Case test(c, local);
        auto nodes = test.cover(V{}, test.Q, test.shifts);
        std::cout << c.u << "/" << c.a << " verified, "
                  << test.shifts.size() << " shifts, " << nodes << " nodes\n";
    }
}
