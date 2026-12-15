// Local count for generator size <=5 and occurrence <=4. ISO C++17.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
using Z = std::int64_t;
using Bits = std::uint64_t;
constexpr int K = 5;
constexpr int limit = 1 << K;
constexpr Z X[3][3] = {{100,58,38},{67,39,19},{50,29,13}};
constexpr Z b = 42;
constexpr Z Q[6][5] = {{},{0,0,252,210,169},{0,0,216,133},
                       {0,0,103,131},{0,0,124,145},{}};
constexpr Z special[5] = {0,0,42,42,0};
int count[limit];
Bits supersets[limit];
Bits bit(int j) { return Bits(1) << j; }

void require(bool test) {
    if (!test) throw std::runtime_error("local check failed");
}

int k;
Z score[limit], minimum;
Bits instances;

// left lists the masks of vertices in T, right the other masks.
std::vector<int> side[2];
const auto &left = side[0], &right = side[1];
std::pair<int,int> sizes[K];

void downsets(Bits remaining, Z running, Z negatives) {
    if (running + negatives >= minimum) return;
    if (!remaining) {
        minimum = running;
        require(minimum >= 0);
        return;
    }
    int a = 1;
    while (!(remaining & bit(a))) ++a;
    remaining ^= bit(a);
    negatives -= std::min(Z(0), score[a]);
    downsets(remaining, running + score[a], negatives);
    // Excluding a also excludes all its supersets.
    Bits removed = remaining & supersets[a];
    for (int j = a+1; removed; ++j) {
        if (removed & bit(j)) {
            removed ^= bit(j);
            negatives -= std::min(Z(0), score[j]);
        }
    }
    downsets(remaining & ~supersets[a], running, negatives);
}

void check() {
    ++instances;
    const int full = (1 << k) - 1;
    int w[limit];
    std::fill(w, w + limit, 1);
    for (const auto &list : side)
        for (int m : list)
            for (int j = m; j; j = (j-1)&m)
                ++w[j];
    require(w[full] <= 3);
    const Z x = X[k-3][w[full]-1];
    int parents = int(std::count(left.begin(), left.end(), full));
    Bits remaining = 0;
    Z negatives = 0;
    for (int a = 1; a <= full; ++a) {
        int forced = full, common = a, c = 1;
        Bits lower = 0;
        for (int m : right) {
            int j = m & a;
            if (!j) {
                forced &= ~m;
            } else {
                common &= m;
                if (j == a) ++c;
                else lower |= bit(j);
            }
        }
        if (forced != a) continue;
        remaining |= bit(a);
        int n = count[a];
        Z value = 12 * (x * (k - 2*n) - b*n);
        for (int e = 1; e <= full; e *= 2)
            if (common & e) value += b * w[e] * (12/c);
        if (!lower) {
            int other = w[a] - c - parents;
            value -= (12/c) * (Q[n][w[a]] * other +
                        (n == 1 ? special[w[a]] : Q[n][w[a]]) * parents);
        }
        // Process each distinct minimal proper mask exactly once.
        for (int j = 1; lower; ++j) {
            if (!(lower & bit(j))) continue;
            lower &= ~supersets[j];
            int members = 0;
            Z total = 0;
            for (int m : right) {
                if ((m & a) != j) continue;
                ++members;
                bool cheap = count[j] == 1 && count[m] >= 3 && m != full;
                total += cheap ? special[w[j]] : Q[count[j]][w[j]];
            }
            value += (12/members) * total;
        }
        score[a] = value;
        negatives += std::min(Z(0), value);
    }
    downsets(remaining, 12*k*x, negatives);
}

void extend(int h);

// Insert position h in the masks of exactly need further vertices of
// side t. Old vertices are selected in increasing index order.
void choose(int h, int t, int need, int start) {
    if (need == 0) {
        if (t == 0) {
            choose(h, 1, sizes[h].second, 0);
            return;
        }
        for (int j = 0; j < h; ++j) {
            bool equal = true;
            for (const auto &list : side)
                for (int m : list)
                    if (((m >> j) ^ (m >> h)) & 1) equal = false;
            if (equal) return;
        }
        extend(h+1);
        return;
    }
    auto &list = side[t];
    Bits seen = 0;
    int old = int(list.size());
    for (int a = start; a < old; ++a) {
        if (seen & bit(list[a])) continue;
        seen |= bit(list[a]);
        list[a] += 1 << h;
        choose(h, t, need-1, a+1);
        list[a] -= 1 << h;
    }
    list.insert(list.end(), need, 1 << h);
    choose(h, t, 0, 0);
    list.resize(old);
}

void extend(int h) {
    if (h == k) {
        check();
        return;
    }
    for (int a = 0; a <= 3; ++a) {
        for (int d = 0; a+d <= 3; ++d) {
            sizes[h] = {a,d};
            if (h > 0 && sizes[h-1] < sizes[h]) continue;
            choose(h, 0, a, 0);
        }
    }
}
} // namespace

int main() {
    for (int i = 1; i < limit; ++i) {
        count[i] = count[i/2] + (i & 1);
        for (int j = i; j < limit; ++j)
            if ((j & i) == i) supersets[i] |= bit(j);
    }
    for (k = 3; k <= K; ++k) {
        minimum = std::numeric_limits<Z>::max();
        instances = 0;
        extend(0);
        std::cout << "k=" << k << " links=" << instances
                  << " minimum=" << minimum << std::endl;
        require(instances > 0 && minimum >= 192 && minimum < std::numeric_limits<Z>::max());
    }
}
