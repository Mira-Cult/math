// Check every order up through the first decrease of gamma_7. See FIRST_DESCENT.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error "Run with assertions enabled"
#endif

using Int = std::int64_t;
using Digits = std::array<int, 5>;

struct Shift {
    Digits q;
    int top;
    int multiplier;

    int cost(const Digits& x, int sign) const {
        int result = 0;
        for (int i = 0; i < 5; ++i)
            result += std::max(0, sign * (multiplier * x[i] + q[i]));
        return result;
    }
};

struct Order {
    int h;
    std::array<Int, 6> g;
    Digits cap;
    std::vector<Shift> shifts;

    Int lower_value(const Digits& x) const {
        Int total = 0;
        for (int i = 0; i < 5; ++i)
            total += x[i] * g[i];
        return total;
    }

    bool canonical(const Digits& x) const {
        Int total = 0;
        for (int i = 0; i < 5; ++i) {
            total += x[i] * g[i];
            if (total >= g[i+1]) return false;
        }
        return true;
    }

    void prepare() {
        int index;
        std::cin >> index;
        assert(std::cin && index == h);
        for (auto& a : g) {
            std::cin >> a;
            assert(std::cin && 1 <= a && a <= 1000000000000LL);
        }
        assert(g[0] == 1);
        int basis[5][6] = {};
        for (int j = 0; j < 5; ++j) {
            assert(g[j] < g[j+1] && g[j+1] <= h * g[j] + 1);
            cap[j] = int((g[j+1] - 1) / g[j]);
            Int value = g[j+1];
            basis[j][j+1] = 1;
            for (int i = j; i >= 0; --i) {
                assert(value / g[i] <= h + 1);
                basis[j][i] = -int(value / g[i]);
                value %= g[i];
            }
        }
        // A sufficient subset of relations, with nonnegative top correction.
        for (int w = 0; w <= 3; ++w) {
            for (int code = 0; code < 7*7*7*7; ++code) {
                int z = code;
                Digits q{};
                for (int j = 0; j < 5; ++j) {
                    int n = (j == 4 ? w : z % 7 - 3);
                    z /= 7;
                    for (int i = 0; i < 5; ++i)
                        q[i] += n * basis[j][i];
                }
                assert(lower_value(q) + w * g[5] == 0);
                for (int m : {1, 2}) {
                    Shift s{q, w, m};
                    if (s.cost(Digits{}, 1) + w <= h && s.cost(cap, -1) <= h - m)
                        shifts.push_back(s);
                }
            }
        }
    }

    // Independent full signed-budget search for the final candidate.
    bool hit(int i, Int target, int p, int n) const {
        if (target < -n * g[i] || target > p * g[i]) return false;
        if (i == 0) return true;
        for (int a = -n; a <= p; ++a)
            if (hit(i-1, target - a * g[i], p - std::max(a, 0), n + std::min(a, 0)))
                return true;
        return false;
    }

    bool admissible(Int value) const {
        for (int m = 1; m * value <= h * g[5]; ++m)
            if (hit(5, m * value, h, h - m)) return false;
        return true;
    }

    void visit(int top, Digits low, Digits high, const std::vector<Shift>& active,
               Digits& best) const {
        if (!canonical(low) || !std::lexicographical_compare(
                low.rbegin(), low.rend(), best.rbegin(), best.rend()))
            return;
        std::vector<Shift> next;
        next.reserve(active.size());
        for (const auto& s : active) {
            int p = h - s.multiplier * top - s.top;
            int n = h - s.multiplier;
            if (s.cost(low, 1) > p || s.cost(high, -1) > n) continue;
            if (s.cost(high, 1) <= p && s.cost(low, -1) <= n) return;
            next.push_back(s);
        }
        if (low == high) {
            best = low;
            return;
        }
        int i = 0;
        for (int j = 1; j < 5; ++j)
            if (high[j] - low[j] > high[i] - low[i]) i = j;
        int mid = (low[i] + high[i]) / 2;
        Digits left = high;
        left[i] = mid;
        visit(top, low, left, next, best);
        low[i] = mid + 1;
        visit(top, low, high, next, best);
    }

    Int first_uncovered(int top) const {
        Digits best = cap;
        ++best[4];  // sentinel beyond every candidate
        visit(top, Digits{}, cap, shifts, best);
        if (best[4] > cap[4]) return 0;
        return top * g[5] + lower_value(best);
    }

    Int seventh() const {
        // Only a starting guess. The final checks certify both sides.
        int top = std::max(1, 3*h / 8);
        while (top > 1 && first_uncovered(top - 1)) --top;
        while (!first_uncovered(top)) {
            ++top;
            assert(top <= h + 1);
        }
        Int value = first_uncovered(top);
        assert(top == 1 || !first_uncovered(top - 1));
        assert(g[5] < value && value <= h * g[5] + 1);
        Int old = value;
        while (!admissible(value)) {
            ++value;
            assert(value <= h * g[5] + 1);
        }
        if (value > old) std::cerr << "order " << h << ", additional blocked trials " << value - old << std::endl;
        return value;
    }
};

int main() {
    Int previous = 7;  // gamma_7(1)
    for (int h = 2; h <= 246; ++h) {
        Order order{};
        order.h = h;
        order.prepare();
        Int value = order.seventh();
        if (h <= 245) assert(previous < value);
        else assert(previous > value);
        if (h == 245) assert(value == 14981306408989LL);
        if (h == 246) assert(value == 14962890868513LL);
        std::cout << h << ' ' << value << std::endl;
        previous = value;
    }
}
