// Local count for generator size <=6 and occurrence <=4. ISO C++17.
#include <algorithm>
#include <array>
#include <cstdint>
#include <functional>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

namespace {
using Z = std::int64_t;
using Bits = std::uint64_t;
constexpr int K = 6;
constexpr int limit = 1 << K;
constexpr Z X[4][3] = {{10000,3902,1450},{4236,2601,967},
                        {3177,1951,725},{2542,0,0}};
constexpr Z b = 2424, transfer = 421;

// Q(n,w,c), or its replacement on a parent when n=1.
Z payment(int n, int w, int c, bool parent) {
    if (n == 1) {
        constexpr Z normal[] = {0,0,15738,13314,10890};
        constexpr Z reduced[] = {0,0,5930,3506,1082};
        if (parent) return c == 1 ? reduced[w] : 0;
        return normal[w];
    }
    constexpr Z pairs[][3] = {{},{},{10568,7501,7376},{7254,7254,5675},
                              {12699,12699,13303},{7291,7291,8907},{}};
    if (w <= c) return 0;
    return pairs[n][w == 2 ? 0 : c];
}

int count[limit];
Bits supersets[limit];
Bits bit(int j) { return Bits(1) << j; }

void require(bool test) {
    if (!test) throw std::runtime_error("local check failed");
}

int k;
Z score[limit], minimum;
Bits instances;
std::vector<int> right_masks;
int sizes[K];

void downsets(Bits remaining, Z running, Z negatives) {
    if (running + negatives >= minimum) return;
    if (!remaining) {
        minimum = running;
        require(minimum >= 168);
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

// Test all p (the number of parents in T) with this multiset R.
void check() {
    const int full = (1 << k) - 1;
    int d[limit];
    std::fill(d, d + limit, 1);
    for (int m : right_masks)
        for (int j = m; j; j = (j-1)&m)
            ++d[j];
    int last = (k == 6 ? 1 : 3) - d[full];
    for (int j = 1; j <= full; ++j)
        last = std::min(last, (count[j] == 1 ? 4 : 3) - d[j]);
    for (int p = 0; p <= last; ++p) {
        ++instances;
        const Z x = X[k-3][d[full]+p-1];
        Bits remaining = 0;
        Z negatives = 0;
        for (int a = 1; a <= full; ++a) {
            int forced = full, common = a;
            Bits classes = bit(a);
            for (int m : right_masks) {
                int j = m & a;
                if (!j) forced &= ~m;
                else {
                    common &= m;
                    classes |= bit(j);
                }
            }
            if (forced != a) continue;
            remaining |= bit(a);
            int n = count[a], c = d[a], h = count[common];
            Z value = 12 * (x * (k - 2*n) - b*n);
            // Each distinct minimal class contributes once. Use h in
            // the lower bound on the sum of edge sizes only the first time.
            for (int j = 1; classes; ++j) {
                if (!(classes & bit(j))) continue;
                classes &= ~supersets[j];
                int members = 0, eligible = 0;
                for (int m : right_masks) {
                    if ((m & a) != j) continue;
                    ++members;
                    if (count[m] >= 3 && m != full) ++eligible;
                }
                Z least = std::numeric_limits<Z>::max();
                int r = count[j];
                for (int w = d[j]+p; w <= (r == 1 ? 4 : 3); ++w) {
                    Z v = (12/c) * b * (h*w + std::max(0,h-1));
                    if (j == a) {
                        v -= (12/c) * ((w-c-p)*payment(n,w,c,false)
                                       + p*payment(n,w,c,true));
                        if (n == 4 && c == 2 && w == 3)
                            v += (d[full] > 1 ? 12 : -12) * transfer;
                    } else {
                        v += (12/members) *
                             ((members-eligible)*payment(r,w,members,false)
                              + eligible*payment(r,w,members,true));
                    }
                    least = std::min(least, v);
                }
                require(least < std::numeric_limits<Z>::max());
                value += least;
                h = 0;
            }
            score[a] = value;
            negatives += std::min(Z(0), value);
        }
        downsets(remaining, 12*k*x, negatives);
    }
}

void extend(int h);

// The masks in position j, restricted to the first prefix positions.
std::array<int,3> key(int j, int prefix) {
    std::array<int,3> result{};
    int used = 0;
    for (int m : right_masks)
        if ((m >> j) & 1)
            result[used++] = m & ((1 << prefix)-1);
    std::sort(result.begin(), result.end(), std::greater<int>());
    return result;
}

// Insert position h in the masks of exactly need further vertices.
// Old vertices are selected in increasing index order.
void choose(int h, int need, int start) {
    if (need == 0) {
        for (int j = 0; j < h; ++j)
            if (sizes[j] == sizes[h] && key(j,j) < key(h,j)) return;
        extend(h+1);
        return;
    }
    Bits seen = 0;
    int old = int(right_masks.size());
    for (int i = start; i < old; ++i) {
        if (seen & bit(right_masks[i])) continue;
        seen |= bit(right_masks[i]);
        right_masks[i] += 1 << h;
        choose(h, need-1, i+1);
        right_masks[i] -= 1 << h;
    }
    right_masks.insert(right_masks.end(), need, 1 << h);
    choose(h, 0, 0);
    right_masks.resize(old);
}

void extend(int h) {
    if (h == k) {
        check();
        return;
    }
    for (int r = 0; r <= (h ? sizes[h-1] : 3); ++r) {
        sizes[h] = r;
        choose(h, r, 0);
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
        require(instances > 0 && minimum < std::numeric_limits<Z>::max());
    }
}
