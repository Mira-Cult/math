// Standalone exact census for maximum effective LCM of six positive weights. Adapted from check_six_run_global.cpp (merged #736).
// g++ -O3 -std=c++20 -Wall -Wextra -Werror this-file.cpp -o census && ./census
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <unordered_map>

namespace {
constexpr int DIM = 6;
constexpr int BOX = 55;
constexpr int TOTAL_LIMIT = DIM * BOX;
constexpr int FIELD = 257; // Every 0/1 minor of order <=6 has |det|<=216.
using Row = std::array<int, DIM>;
using Family = std::uint64_t;
using Counts = std::array<std::uint64_t, TOTAL_LIMIT + 1>;

std::unordered_map<Family, bool> memo;
Counts all{}, primitive{}, covering{}, survivors{};
std::uint64_t visited = 0;
int largest = 0;

bool span_effective(Family family) {
    if (auto it = memo.find(family); it != memo.end())
        return it->second;
    const Family original = family;
    std::array<Row, DIM> basis{};
    auto reduce_or_append = [&](Row row, bool append) {
        for (int j = 0; j < DIM; ++j) {
            if (!row[j]) continue;
            if (!basis[j][j]) {
                if (append) basis[j] = row;
                return false; // The row is independent of the old span.
            }
            const int a = basis[j][j], b = row[j];
            for (int h = j; h < DIM; ++h)
                row[h] = (a * row[h] - b * basis[j][h] + FIELD * FIELD) % FIELD;
        }
        return true;
    };
    while (family) {
        const unsigned m = std::countr_zero(family);
        family &= family - 1;
        Row r{};
        for (int j = 0; j < DIM; ++j) r[j] = (m >> j) & 1u;
        reduce_or_append(r, true);
    }
    Row ones{};
    ones.fill(1);
    const bool answer = reduce_or_append(ones, false);
    memo.emplace(original, answer);
    return answer;
}

void evaluate(const Row& d, int k) {
    ++visited;
    ++all[k];
    if (k <= 10 || 2 * d.back() > k) return;
    if (std::accumulate(d.begin(), d.end(), 0,
                        [](int a, int b) { return std::gcd(a, b); }) != 1)
        return;
    ++primitive[k];

    int sum[64]{};
    Family levels[TOTAL_LIMIT / 2 + 1];
    const int lo = d.back(), hi = k / 2;
    for (int a = lo; a <= hi; ++a) levels[a] = 0;
    for (unsigned m = 1; m < 63; ++m) {
        const int a = sum[m] = sum[m & (m - 1)] + d[std::countr_zero(m)];
        if (lo <= a && a <= hi) levels[a] |= Family{1} << m;
    }
    int cover_gcd = k;
    for (int a = lo; a <= hi; ++a) {
        unsigned covered = 0;
        for (Family v = levels[a]; v && covered != 63; v &= v - 1)
            covered |= std::countr_zero(v);
        if (covered == 63) cover_gcd = std::gcd(cover_gcd, a);
    }
    if (k / cover_gcd <= 10) return;
    ++covering[k];

    int actual_gcd = k;
    for (int a = lo; a <= hi && actual_gcd != 1; ++a) {
        unsigned covered = 0;
        for (Family v = levels[a]; v && covered != 63; v &= v - 1)
            covered |= std::countr_zero(v);
        if (covered == 63 && span_effective(levels[a]))
            actual_gcd = std::gcd(actual_gcd, a);
    }
    const int result = k / actual_gcd;
    if (result > 10) {
        ++survivors[result];
        largest = result > largest ? result : largest;
    }
}

void enumerate(Row& d, int pos, int lo, int sum) {
    if (pos == DIM) {
        evaluate(d, sum);
        return;
    }
    for (int a = lo; a <= BOX; ++a) {
        d[pos] = a;
        enumerate(d, pos + 1, a, sum + a);
    }
}

std::uint64_t total(const Counts& c) {
    return std::accumulate(c.begin(), c.end(), std::uint64_t{0});
}
} // namespace

int main() {
    Row d{};
    enumerate(d, 0, 1, 0);
    std::cout << "sorted_positive_six_vectors " << visited << '\n';
    std::cout << "primitive_nondominant_sum_gt_10 " << total(primitive) << '\n';
    std::cout << "cover_gcd_survivors " << total(covering) << '\n';
    std::cout << "distinct_rank_tests " << memo.size() << '\n';
    std::cout << "k0 count\n";
    for (int k = 11; k <= TOTAL_LIMIT; ++k)
        if (survivors[k]) std::cout << k << ' ' << survivors[k] << '\n';
    std::cout << "max_k " << largest << '\n';
    if (visited != 50063860ULL || largest != 21) return EXIT_FAILURE;
    return EXIT_SUCCESS;
}
