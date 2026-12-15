// Prescribing a last exchange across an unbalanced binary 3-separation.
// Compile with -O3 -std=c++20. No input.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
constexpr int limit = 7;
constexpr int states = 1 << (2*limit - 2);
using Word = std::uint64_t;
using Matrix = std::array<int, limit>;  // columns are bit sets on R
using RowSets = std::bitset<1 << limit>;
using Minors = std::array<RowSets, 1 << (limit-2)>;
using Nine = std::array<int, 9>;
using Table = std::array<Nine, 9>;

int size(int x) { return std::popcount(unsigned(x)); }
int low(int x) { return x & -x; }
int index_of(int x) { return std::countr_zero(unsigned(x)); }
int dot(int x, int y) { return size(x & y) % 2; }

int n;             // rank of the small side
int R, J;          // full row and column masks, on n and n-2 bits
int immediate;     // flag above the 2n-2 bits for possible first labels
Matrix D, G;       // first and second tests, D transpose times G is identity

struct Counts {
    Word first, pairs, adjacent, flexible, balanced, defect, failures;
};
Counts count;

int rank(const Matrix& a, int rows, int cols) {
    Matrix pivot{};
    int r = 0;
    for (int z = cols; z; z -= low(z)) {
        int x = a[index_of(z)] & rows;
        while (x) {
            int& b = pivot[index_of(x)];
            if (b) x ^= b;
            else { b = x; ++r; break; }
        }
    }
    return r;
}

// For column set j, m[j][i] is det a[i,j]. Expand at its first column.
// Mask off all row sets containing x before adjoining that row by a shift.
RowSets without[limit];

Minors minors(const Matrix& a) {
    Minors m{};
    m[0].set(0);
    for (int j = 1; j <= J; ++j) {
        int c = index_of(j);
        for (int x = a[c]; x; x -= low(x))
            m[j] ^= (m[j ^ low(j)] & without[index_of(x)]) << low(x);
    }
    return m;
}

// Cofactors of one additional column on row set i, with |i| = |j|+1.
int relation(int i, int j, const Minors& m) {
    int u = 0;
    for (int x = i; x; x -= low(x))
        if (m[j][i ^ low(x)]) u |= low(x);
    return u;
}

int key(int i, int j) { return (j << n) | i; }
struct Move { int from, labels; };
struct Node {
    int i, j, k;                      // moved rows and columns, combined key
    std::vector<Move> previous;       // possible moves from before the first transfer
    std::vector<int> finish;          // reversed prefixes after the second transfer
    int u, v;                         // two cofactor vectors between transfers
};
std::vector<Node> before, between;
int p, q;

// Precompute all states that the first test permits. Within each list,
// removing a row and a column decreases the column mask and hence the index.
void setup() {
    p = q = 0;
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < i; ++j)
            if (rank(D, R ^ (1<<i) ^ (1<<j), J) == n-2) {
                p = 1 << i;
                q = 1 << j;
            }
    if (!p) throw std::logic_error("D has dependent columns");

    auto m = minors(D);
    before.clear();
    between.clear();
    for (int j = 0; j <= J; ++j)
        for (int i = 1; i <= R; ++i) {
            int difference = size(i) - size(j);
            if (difference != 0 && difference != 1) continue;
            Node w{i, j, key(i,j), {}, {}, 0, 0};
            if (difference == 0) {
                if (!m[j][i]) continue;
                for (int x = i; x; x -= low(x))
                    for (int y = j; y; y -= low(y))
                        if (m[j ^ low(y)][i ^ low(x)])
                            w.previous.push_back({key(i ^ low(x), j ^ low(y)),
                                                  low(x) | (low(y) << n)});
                before.push_back(std::move(w));
            } else {
                w.u = relation(i, j, m);
                w.v = relation(R ^ i, J ^ j, m);
                if (!w.u || !w.v) continue;
                for (int x = w.u; x; x -= low(x))
                    w.previous.push_back({key(i ^ low(x), j), low(x) | immediate});
                for (int x = w.v; x; x -= low(x))
                    w.finish.push_back(key(R ^ i ^ low(x), J ^ j));
                between.push_back(std::move(w));
            }
        }
}

// Directions 1,2,3 are a,b,a+b. The projection onto ker G^T along
// the columns of D sends p,q to a,b. A nonzero restriction of the
// cofactor functional u to the plane vanishes on exactly one direction.
int project(int x) {
    int result = x;
    for (int j = 0; j < n-2; ++j)
        if (dot(x, G[j])) result ^= D[j];
    return result;
}
int direction(int u, int a, int b) { return 2*dot(u,a) + dot(u,b); }
bool compatible(int t, int s) { return t/3 != s/3 && t%3 != s%3; }
bool distinct(int s) { return s/3 != s%3; }
int reverse_pair(int s) { return 3*(s%3) + s/3; }

struct Data {
    int entry[states];  // first-label masks upon entering a between state
    int pair[states];   // directions, or -1
    bool exit[states];  // can transfer out and finish
};

Table adjacent(Data& data) {
    auto m = minors(G);
    int reach[states]{};
    reach[0] = immediate;  // the empty prefix is available
    for (const auto& w : before)
        if (m[w.j][w.i])
            for (auto [s,h] : w.previous) reach[w.k] |= s ? reach[s] : h;

    Nine markers{};
    int a = project(p), b = project(q);
    for (const auto& w : between) {
        int u = direction(w.u, a, b), v = direction(w.v, a, b);
        int k = w.k;
        data.pair[k] = (u && v) ? 3*(u-1) + (v-1) : -1;
        if (data.pair[k] < 0) continue;
        data.entry[k] = 0;
        for (auto [s,h] : w.previous) data.entry[k] |= s ? reach[s] : h;
        data.exit[k] = false;
        for (int s : w.finish)
            if (reach[s]) { data.exit[k] = true; break; }
        if (data.exit[k]) markers[data.pair[k]] |= data.entry[k];
    }
    Table result{};
    for (int t = 0; t < 9; ++t)
        for (int s = 0; s < 9; ++s)
            if (compatible(t,s)) result[t][s] = markers[s];
    return result;
}

Table flexible(const Data& data) {
    Nine paths[states]{};
    Table result{};
    for (const auto& w : between) {
        int k = w.k, s = data.pair[k];
        if (s < 0) continue;
        for (int t = 0; t < 9; ++t) if (compatible(t,s)) {
            int first = data.entry[k];
            for (int x = w.i; x; x -= low(x))
                for (int y = w.j; y; y -= low(y))
                    first |= paths[key(w.i ^ low(x), w.j ^ low(y))][t];
            paths[k][t] = first;
            if (data.exit[k]) result[t][s] |= first;
        }
    }
    return result;
}

// table[t][s] is the set of available first labels for input t and
// final directions s, with an extra bit for an immediate first transfer.
bool passes(const Table& table) {
    int all = immediate-1;
    int inside = 0, diagonal = all;
    bool outside = false;
    std::array<bool,9> active{};
    for (int t = 0; t < 9; ++t) {
        int cover = 0;
        for (int s = 0; s < 9; ++s)
            if (!distinct(s)) cover |= table[t][s];
        diagonal &= cover;
        active[t] = (cover & immediate) != 0;
    }
    for (int s = 0; s < 9; ++s) if (distinct(s)) {
        int labels = all;
        bool universal = true;
        for (int t = 0; t < 9; ++t) if (compatible(t,s)) {
            labels &= table[t][s];
            if (!table[t][s]) universal = false;
        }
        if (!universal) continue;
        outside = true;
        inside |= labels;
        for (int t = 0; t < 9; ++t) {
            if (!distinct(t) && !compatible(t,s)) active[t] = true;
            if ((table[t][s] & immediate) &&
                (distinct(t) || (table[t][reverse_pair(s)] & immediate)))
                active[t] = true;
        }
    }
    return outside && ((inside | diagonal) == all) &&
           std::all_of(active.begin(), active.end(), [](bool x){return x;});
}

bool balanced() {
    for (int i = 1; i <= R; ++i)
        for (int j = 1; j <= J; ++j)
            if (size(i) == size(j) && size(i) >= 2 &&
                rank(D,R ^ i,j) == 1 && rank(G,R ^ i,j) == 1) return true;
    return false;
}
bool small_defect() {
    for (int i = 1; i <= R; ++i)
        for (int j = 1; j <= J; ++j) {
            int r = std::min(rank(D,R ^ i,j), rank(G,R ^ i,j));
            if (size(i)-size(j)+2*r < 2) return true;
        }
    return false;
}

void test() {
    ++count.pairs;
    Data data;
    if (passes(adjacent(data))) { ++count.adjacent; return; }
    if (passes(flexible(data))) { ++count.flexible; return; }
    if (balanced()) { ++count.balanced; return; }
    if (small_defect()) { ++count.defect; return; }
    ++count.failures;
}

std::array<std::vector<int>,limit> choices;

void duals(int j) {
    if (j >= limit) throw std::logic_error("column bound");
    if (j == n-2) { test(); return; }
    for (int g : choices[j]) {
        bool ok = true;
        for (int i = 0; i < j; ++i)
            if (size(g ^ G[i]) < 2) ok = false;
        if (ok) { G[j] = g; duals(j+1); }
    }
}

// Canonical keys for partial D, up to independent permutations of R and J.
Word canonical(int length) {
    Matrix order{};
    std::iota(order.begin(), order.end(), 0);
    Word best = ~Word(0);
    do {
        Matrix rows{};
        for (int j = 0; j < length; ++j)
            for (int x = D[order[j]]; x; x -= low(x))
                rows[index_of(x)] |= 1 << j;
        for (int i = 1; i < n; ++i)
            for (int j = i; j > 0 && rows[j-1] > rows[j]; --j)
                std::swap(rows[j-1], rows[j]);
        Word key = 0;
        for (int i = 0; i < n; ++i) key = (key << length) | rows[i];
        best = std::min(best, key);
    } while (std::next_permutation(order.begin(), order.begin()+length));
    return best;
}
std::set<Word> seen[limit];

void primal(int j) {
    if (j == n-2) {
        ++count.first;
        setup();
        for (auto& c : choices) c.clear();
        for (int g = 1; g <= R; ++g) if (size(g) >= 3) {
            int mask = 0;
            for (int i = 0; i < j; ++i) mask |= dot(D[i],g) << i;
            if (size(mask) == 1) choices[index_of(mask)].push_back(g);
        }
        duals(0);
        return;
    }
    for (int a = 1; a <= R; ++a) if (size(a) >= 3) {
        bool ok = true;
        for (int i = 0; i < j; ++i)
            if (size(a ^ D[i]) < 2) ok = false;
        if (!ok) continue;
        // Within each class of equal rows one can put the new ones first.
        for (int i = 0; i < n && ok; ++i) if (!(a >> i & 1))
            for (int h = i+1; h < n; ++h) if (a >> h & 1) {
                bool equal = true;
                for (int k = 0; k < j; ++k)
                    if (((D[k] >> h) ^ (D[k] >> i)) & 1) equal = false;
                if (equal) ok = false;
            }
        if (!ok) continue;
        D[j] = a;
        if (rank(D,R,(2 << j)-1) != j+1) continue;
        if (seen[j].insert(canonical(j+1)).second) primal(j+1);
    }
}
} // namespace

int main() {
    bool failure = false;
    for (n = 4; n <= limit; ++n) {
        R = (1 << n)-1;
        J = (1 << (n-2))-1;
        immediate = 1 << (2*n-2);
        for (auto& s : seen) s.clear();
        for (int i = 0; i < n; ++i)
            for (int x = 0; x <= R; ++x) without[i].set(x, !(x >> i & 1));
        count = {};
        primal(0);
        std::cout << n << " D " << count.first << " pairs " << count.pairs
                  << " adjacent " << count.adjacent << " flexible " << count.flexible
                  << " balanced " << count.balanced << " defect " << count.defect
                  << " failures " << count.failures << '\n' << std::flush;
        if (count.failures) failure = true;
    }
    return failure;
}
