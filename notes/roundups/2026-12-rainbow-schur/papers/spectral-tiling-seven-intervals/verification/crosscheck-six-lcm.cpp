// Cross-check for all 1 <= d_1 <= ... <= d_6 <= 55.
// Independent counting loop: ascending six-subsets of [0,60), both halves of
// the levels, no gcd(d), dominance, or complementary-level filter, and exact
// integer elimination instead of modular row reduction.
// g++ -O3 -std=c++20 this-file.cpp -o census-crosscheck && ./census-crosscheck
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>

namespace {
using Word = std::uint64_t;

int rank(Word masks, bool augment) {
    // After j eliminations absolute entries are <= 2^(2^j - 1).
    // Only the first five pivot columns can require elimination; even
    // their products/updates fit within 2^31, safely inside int64_t.
    std::int64_t matrix[63][6]{};
    std::size_t n = 0;
    for (unsigned m = 1; m < 63; ++m) {
        if ((masks >> m) & Word(1)) {
            for (unsigned c = 0; c < 6; ++c) matrix[n][c] = (m >> c) & 1u;
            ++n;
        }
    }
    if (augment) {
        for (unsigned c = 0; c < 6; ++c) matrix[n][c] = 1;
        ++n;
    }
    std::size_t r = 0;
    for (unsigned c = 0; c < 6; ++c) {
        auto a = r;
        while (a < n && !matrix[a][c]) ++a;
        if (a == n) continue;
        if (c == 5) return static_cast<int>(r + 1);
        for (unsigned j = c; j < 6; ++j) std::swap(matrix[a][j], matrix[r][j]);
        for (auto k = r + 1; k < n; ++k) {
            auto h = matrix[k][c];
            if (!h) continue;
            const auto p = matrix[r][c];
            for (unsigned j = c; j < 6; ++j)
                matrix[k][j] = p * matrix[k][j] - h * matrix[r][j];
        }
        ++r;
    }
    return static_cast<int>(r);
}

bool effective(Word family) {
    static std::map<Word, bool> cache;
    if (auto it = cache.find(family); it != cache.end()) return it->second;
    return cache.emplace(family, rank(family, false) == rank(family, true)).first->second;
}

int lcm_levels(const std::array<int, 6>& d, int k) {
    if (k <= 10) return 1;
    std::array<int, 64> sums{};
    unsigned bound = 1;
    for (int x : d) {
        for (unsigned b = 0; b < bound; ++b) sums[bound + b] = sums[b] + x;
        bound *= 2;
    }
    std::array<unsigned, 331> cover{};
    for (unsigned m = 1; m < 63; ++m) cover[sums[m]] |= m;
    int cover_gcd = k;
    for (int s = 1; s < k; ++s) if (cover[s] == 63) cover_gcd = std::gcd(cover_gcd, s);
    if (k / cover_gcd <= 10) return 1;
    std::array<Word, 331> family{};
    for (unsigned m = 1; m < 63; ++m)
        if (cover[sums[m]] == 63) family[sums[m]] |= Word{1} << m;
    int g = k;
    for (int s = 1; s < k; ++s)
        if (family[s] && effective(family[s])) g = std::gcd(g, s);
    return k / g;
}
}

int main() {
    std::uint64_t total = 0;
    std::array<unsigned, 331> by_sum{};
    std::array<int, 6> pos{0, 1, 2, 3, 4, 5};
    for (;;) {
        std::array<int, 6> d{};
        for (int j = 0; j < 6; ++j) d[j] = pos[j] - j + 1;
        ++total;
        const int k = std::accumulate(d.begin(), d.end(), 0);
        const int result = lcm_levels(d, k);
        if (result > 10) ++by_sum[result];
        int j = 5;
        while (j >= 0 && pos[j] == 54 + j) --j;
        if (j < 0) break;
        ++pos[j];
        for (int h = j + 1; h < 6; ++h) pos[h] = pos[h - 1] + 1;
    }
    std::cout << "TOTAL " << total << '\n';
    for (int k = 11; k <= 330; ++k)
        if (by_sum[k]) std::cout << "BY_K0 " << k << ' ' << by_sum[k] << '\n';
    if (total != 50063860ULL || by_sum[21] == 0) return 1;
    return std::accumulate(by_sum.begin() + 22, by_sum.end(), 0U) != 0;
}
