// Continuous box certificates for FIRST_FAILURE.md. Input from first_failure.py.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <string>
#include <vector>

#ifdef NDEBUG
#error Run with assertions enabled
#endif
static_assert(std::numeric_limits<int>::digits >= 31);
using I = std::int64_t;

template<int d> struct Cover {
    using V = std::array<int, d>;
    using Wide = std::array<I, d>;
    struct Shift {
        V c;
        int p, q_minus_sum;
    };

    int H, T;
    std::array<V, d> col;
    V side, target;
    std::vector<Shift> shifts;
    std::array<std::vector<Shift>, 256> scratch;
    std::uint64_t nodes = 0, local = 0;

    static int sum(const V& x) {
        return std::accumulate(x.begin(), x.end(), 0);
    }

    static int positive(const V& x, const V& c) {
        int a = 0;
        for (int i = 0; i < d; ++i) a += std::max(0, x[i] - c[i]);
        return a;
    }

    static I floor_div(I x, I y) {
        assert(y > 0);
        return x / y - int(x % y < 0);
    }

    // Update c = -H L n / m by specifying a carry n_i.
    Wide extend(int m, Wide c, int i, I k) const {
        assert(-4096 <= k && k <= 4096);
        for (int j = 0; j <= i; ++j) c[j] -= k * (col[i][j] / m);
        return c;
    }

    void add(int m, const Wide& w) {
        V c;
        for (int i = 0; i < d; ++i) {
            assert(-H <= w[i] && w[i] <= 2 * H);
            c[i] = int(w[i]);
        }
        shifts.push_back({c, H / m - T, H / m - sum(c)});
    }

    // Generate useful obstructions. Omitting a shift can only weaken a cover.
    void generate(int m, Wide c, int i, I p, I q) {
        if (i < 0) {
            add(m, c);
            return;
        }
        const I step = side[i] / m;
        const I first = -floor_div(p + c[i] - 1, step);
        const I last = floor_div(q + side[i] - c[i] - 1, step);
        for (I k = first; k <= last; ++k) {
            const Wide y = extend(m, c, i, k);
            generate(m, y, i - 1, p - std::max(I{0}, -y[i]),
                     q - std::max(I{0}, y[i] - side[i]));
        }
    }

    void check(V lo, V hi, const std::vector<Shift>& prev, unsigned depth) {
        ++nodes;
        assert(depth < scratch.size());
        auto& out = scratch[depth];
        out.clear();
        const V old_lo = lo, old_hi = hi;
        int sl = sum(lo), sh = sum(hi);
        for (const Shift& s : prev) {
            // Require P(x-c) >= p or N(x-c) >= q. Use N = P - sum(x-c).
            const int pl = positive(lo, s.c);
            if (pl >= s.p) continue;
            const int ph = positive(hi, s.c);
            if (ph >= sh + s.q_minus_sum) continue;
            const int a = ph - s.p, b = pl - sl - s.q_minus_sum;
            if (a < 0 && b < 0) return;
            if (b < 0) {
                // Each positive summand can lose at most a from its maximum.
                for (int i = 0; i < d; ++i) {
                    const int x = hi[i] - a;
                    if (x > s.c[i] && x > lo[i]) {
                        sl += x - lo[i];
                        lo[i] = x;
                    }
                }
            } else if (a < 0) {
                for (int i = 0; i < d; ++i) {
                    const int x = lo[i] + b;
                    if (x < s.c[i] && x < hi[i]) {
                        sh -= hi[i] - x;
                        hi[i] = x;
                    }
                }
            }
            out.push_back(s);
        }

        if constexpr (d == 9) {
            bool near = true;
            for (int i = 0; i < d; ++i)
                if (lo[i] < target[i] - H / 20000 ||
                    hi[i] > target[i] + H / 20000) near = false;
            if (near) {
                ++local;
                return;
            }
        }
        int j = 0;
        for (int i = 1; i < d; ++i)
            if (hi[i] - lo[i] > hi[j] - lo[j]) j = i;
        if (hi[j] - lo[j] < 2) {
            assert(lo != old_lo || hi != old_hi);  // fail on an unresolved box
            check(lo, hi, out, depth + 1);
            return;
        }
        const int mid = (lo[j] + hi[j]) / 2;
        V left_hi = hi;
        left_hi[j] = mid;
        check(lo, left_hi, out, depth + 1);
        lo[j] = mid;  // real boxes share their boundary
        check(lo, hi, out, depth + 1);
    }

    void run(int slab) {
        std::cin >> H >> T;
        assert(std::cin && H == (d == 9 ? 7920000 : 4752000));
        assert(T == (d == 9 ? 2410500 : 1245952));
        for (int i = 0; i < d; ++i) {
            for (int j = 0; j < d; ++j) {
                int& x = col[i][j];
                std::cin >> x;
                assert(std::cin && -H <= x && x <= H && x % 2 == 0);
                if (j > i) assert(x == 0);
            }
            side[i] = -col[i][i];
            assert(side[i] > 0);
        }
        assert(side[0] == H);
        generate(1, Wide{}, d - 1, H - T, H);
        if constexpr (d == 9) {
            for (auto& x : target) {
                std::cin >> x;
                assert(std::cin && 0 <= x && x <= H);
            }
            generate(2, Wide{}, d - 1, H / 2 - T, H / 2);
        } else {
            const V n{0, 0, 0, 1, -2, 1, 0, 1, 0, 1};
            Wide c{};
            for (int i = 0; i < d; ++i) c = extend(2, c, i, n[i]);
            add(2, c);
        }
        const int count = (d == 9 ? 8 : 16);
        assert(0 <= slab && slab < count && H % count == 0);
        V lo{}, hi = side;
        lo[0] = slab * (H / count);
        hi[0] = (slab + 1) * (H / count);
        check(lo, hi, shifts, 0);
        std::cout << d + 2 << " slab " << slab << "/" << count
                  << " shifts " << shifts.size() << " nodes " << nodes
                  << " local " << local << " passed\n";
    }
};

int main(int argc, char** argv) {
    assert(argc == 3);
    const int k = std::stoi(argv[1]), slab = std::stoi(argv[2]);
    assert(k == 11 || k == 12);
    if (k == 11) Cover<9>{}.run(slab);
    else Cover<10>{}.run(slab);
}
