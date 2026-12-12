// Dense case of the rank-seven proof. Compile with C++20.
// Standard input is the output of rank_seven_lift.py --patterns.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>

namespace {
using Rows = std::array<int, 7>;
using Triple = std::array<int, 3>;
std::array<Triple, 35> triples;
std::array<std::array<int, 4>, 35> disjoint;
std::array<std::array<int, 35>, 128> project;
std::array<bool, 64> anchor;
std::array<bool, 1 << 18> possibly_bad;

int size(int x) {
    return std::popcount(static_cast<unsigned>(x));
}

void prepare() {
    int a, b, count = 0;
    while (std::cin >> a >> b) {
        possibly_bad.at(a | (b << 9)) = true;
        ++count;
    }
    if (count != 1854) throw std::runtime_error("Expected 1854 patterns");
    // We have possibly removed support entries. Reject a projection as
    // bad if any enlargement of it could be a nonserial pattern.
    for (int m = (1 << 18)-1; m > 0; --m)
        if (possibly_bad[m])
            for (int x = m; x; x &= x-1)
                possibly_bad[m ^ (x & -x)] = true;

    int j = 0;
    for (int t = 0; t < 128; ++t) if (size(t) == 3) {
        int k = 0;
        for (int i = 0; i < 7; ++i)
            if ((t >> i) & 1) triples[j][k++] = i;
        for (int x = 0; x < 128; ++x)
            for (int i = 0; i < 3; ++i)
                project[x][j] |= ((x >> triples[j][i]) & 1) << i;
        ++j;
    }
    for (int i = 0; i < 35; ++i) {
        int mask = 0, k = 0;
        for (int u : triples[i]) mask |= 1 << u;
        for (int t = 0; t < 35; ++t)
            if (!project[mask][t]) disjoint[i][k++] = t;
    }
    for (int u = 0; u < 8; ++u)
        for (int v = 0; v < 8; ++v)
            anchor[u | (v << 3)] = (u | v) == 7 && size(u & v) >= 2;
}

bool has_witness(const Rows& p, const Rows& q) {
    std::array<int, 35> status{};  // 0 unknown, 1 clean, 2 possibly bad
    auto clean = [&](int t) {
        if (!status[t]) {
            Rows h;
            for (int i = 0; i < 7; ++i)
                h[i] = project[p[i]][t] | (project[q[i]][t] << 9);
            status[t] = 1;
            for (auto [a, b, c] : triples)
                if (possibly_bad[h[a] | (h[b] << 3) | (h[c] << 6)]) {
                    status[t] = 2;
                    break;
                }
        }
        return status[t] == 1;
    };
    for (int t = 0; t < 35; ++t) {
        auto [a, b, c, d] = disjoint[t];
        if (!clean(a) || !clean(b) || !clean(c) || !clean(d)) continue;
        if (clean(t)) return true;
        int n = 0;
        for (int i = 0; i < 7; ++i)
            n += anchor[project[p[i]][t] | (project[q[i]][t] << 3)];
        if (n >= 2) return true;
    }
    return false;
}

Rows p, q, used;
std::uint64_t total, remaining;

void enumerate(int i, bool single) {
    if (i == 7) {
        ++total;
        if (!has_witness(p, q)) ++remaining;
        return;
    }
    for (int a = 0; a < 7; ++a) if (used[a] < 2) {
        ++used[a];
        if (!single && used[a] == 1) {
            // An isolated one-edge component reserves its column.
            ++used[a];
            q[i] = 127 ^ (1 << a);
            enumerate(i+1, true);
            --used[a];
        }
        for (int b = a+1; b < 7; ++b) if (used[b] < 2) {
            ++used[b];
            q[i] = 127 ^ (1 << a) ^ (1 << b);
            enumerate(i+1, single);
            --used[b];
        }
        --used[a];
    }
}
}  // namespace

int main() {
    prepare();
    for (int shape : {7, 52, 43, 322, 61, 421, 331, 2221}) {
        int start = 0;
        for (int m = shape; m; m /= 10) {
            int s = m % 10;
            for (int i = 0; i < s; ++i)
                p[start+i] = 127 ^ ((1 << (start+i)) | (1 << (start+(i+1)%s)));
            start += s;
        }
        total = remaining = 0;
        enumerate(0, false);
        std::cout << shape << ' ' << total << ' ' << remaining << std::endl;
        if (remaining) throw std::runtime_error("No witness");
    }
}
