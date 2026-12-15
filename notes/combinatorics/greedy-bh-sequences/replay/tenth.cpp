// Continuous localization with coordinate bounds for TENTH.md.
#ifdef NDEBUG
#error "Compile with assertions enabled"
#endif

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using I = std::int64_t;
using V = std::array<I, 8>;

struct Data {
    I alpha;
    V sixth;
    I b;
    V seventh;   // Denominator b, extended by zeros
    I d;
    V eighth;    // Denominator d
    I a;
    V ninth;     // Denominator a
    I f;
    V y;         // Witness and top, denominator f
    I u;
};

constexpr Data cases[] = {
    {5, {1,23,7,6,16}, 5, {53,58,11,76,33,56}, 10, {139,251,61,100,40,43,117},
     100, {1322,2798,1357,35,1133,733,472,929},
     1200, {75,23805,9607,2420,8462,10975,10540,4959}, 12719},
    {25, {24,18,6,8,16}, 2, {0,1,21,35,16,23}, 20, {211,221,282,244,265,142,212},
     360, {4696,9818,1930,3486,2193,1576,1981,4123},
     5400, {140577,73871,43134,8059,15893,39659,21260,31759}, 47611}
};

struct Shift {
    I m;
    V q;
    I positive(const V& x) const {
        I p = 0;
        for (int i = 0; i < 8; ++i) p += std::max<I>(0, m*x[i] + q[i]);
        return p;
    }
    I negative(const V& x) const {
        I p = 0;
        for (int i = 0; i < 8; ++i) p += std::max<I>(0, -m*x[i] - q[i]);
        return p;
    }
};

I floor_div(I a, I b) {
    assert(b > 0);
    return a / b - (a % b < 0);
}

struct Case {
    I H, T, radius;
    V Q, witness;
    std::array<V, 8> cols;
    std::vector<Shift> shifts;

    explicit Case(const Data& c) {
        I D = 1000 * c.f;
        assert(D % c.a == 0 && D % c.b == 0 && D % c.d == 0);
        H = 30 * D;
        T = 1000 * c.u;
        radius = D / 100;
        Q = {H, H, 15*D, 20*D, 16*D, (D/c.b)*c.seventh[5],
             (D/c.d)*c.eighth[6], (D/c.a)*c.ninth[7]};
        cols = {V{-H}, V{0,-H}, V{-15*D,15*D,-15*D},
                V{-c.alpha*D,-5*D,-5*D,-20*D}, V{}, V{}, V{}, V{}};
        for (int i = 0; i < 8; ++i) {
            cols[4][i] = -D * c.sixth[i];
            cols[5][i] = -(D/c.b) * c.seventh[i];
            cols[6][i] = -(D/c.d) * c.eighth[i];
            cols[7][i] = -(D/c.a) * c.ninth[i];
            witness[i] = 1000 * c.y[i];
            assert(0 <= witness[i] && witness[i] <= Q[i]);
        }
        assert(T > 0 && 4*T > H);
        for (I m = 1; m*T < H; ++m) enumerate(m, 7, V{});
        for (const Shift& s : shifts)
            assert(s.positive(witness) >= H - s.m*T || s.negative(witness) >= H);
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
        std::vector<Shift> active;
        active.reserve(std::min<std::size_t>(options.size(), 1000));
        for (const Shift& s : options) {
            I m = s.m, p = H - m*T;
            if (s.negative(hi) >= H || s.positive(lo) >= p) continue;
            I n = s.negative(lo) - H;
            I t = s.positive(hi) - p;
            if (n < 0 && t < 0) return 1;
            // One side fails throughout. Each summand on the other side
            // can lose at most the available slack. Round outwards.
            if (n < 0) {
                for (int i = 0; i < 8; ++i)
                    if (m*hi[i] + s.q[i] > t)
                        lo[i] = std::max(lo[i], hi[i] - (t+m-1)/m);
            } else if (t < 0) {
                for (int i = 0; i < 8; ++i)
                    if (-m*lo[i] - s.q[i] > n)
                        hi[i] = std::min(hi[i], lo[i] + (n+m-1)/m);
            }
            active.push_back(s);
        }
        bool inside = true;
        int j = 0;
        for (int i = 0; i < 8; ++i) {
            if (lo[i] < witness[i]-radius || hi[i] > witness[i]+radius) inside = false;
            if (hi[i]-lo[i] > hi[j]-lo[j]) j = i;
        }
        if (inside) return 1;
        assert(hi[j]-lo[j] >= 2);
        I mid = (lo[j] + hi[j])/2;
        V end = hi;
        end[j] = mid;
        auto left = cover(lo, end, active);
        lo[j] = mid;
        return 1 + left + cover(lo, hi, active);
    }
};

int main() {
    for (const Data& c : cases) {
        Case test(c);
        auto nodes = test.cover(V{}, test.Q, test.shifts);
        std::cout << c.u << "/" << c.f << " localized, "
                  << test.shifts.size() << " shifts, " << nodes << " nodes\n";
    }
}
