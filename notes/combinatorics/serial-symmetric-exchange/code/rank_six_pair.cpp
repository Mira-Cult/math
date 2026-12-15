// Finite test for a prescribed pair in a full rank-six exchange.
// Input from rank_six_pair.py. Compile with -O3 -std=c++20.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

namespace {
using Word = std::uint64_t;
using Supports = std::array<int, 2>;
using Four = std::array<int, 4>;

constexpr int B = 63;
constexpr int patterns = 1854;
constexpr int triples = 20;

int size(int a) { return std::popcount(unsigned(a)); }
int first(int a) { return a & -a; }
int index_of(int a) { return std::countr_zero(unsigned(a)); }
bool has(int a, int i) { return (a >> i) & 1; }

// Sets of the 256 possibilities for the entries of a column on X.
struct Choices {
    Word words[4]{};

    void add(int i) { words[i / 64] |= Word{1} << (i % 64); }
    bool any() const { return words[0] | words[1] | words[2] | words[3]; }
    int count() const {
        int n = 0;
        for (Word w : words) n += std::popcount(w);
        return n;
    }
    int pop() {
        for (int j = 0; j < 4; ++j) {
            if (Word w = words[j]) {
                words[j] &= w - 1;
                return 64*j + std::countr_zero(w);
            }
        }
        throw std::logic_error("empty choice set");
    }
    void keep(const Choices& other) {
        for (int i = 0; i < 4; ++i) words[i] &= other.words[i];
    }
};
using Domains = std::array<Choices, 6>;

std::vector<int> pairs, trip;
int pair_index[64], triple_index[64], containing[64];
std::array<int, 3> members[64];
bool bad[64][64][64], bad_two[64][64], bad_one[64];
std::bitset<patterns> by_bit[18][2];
int matching[64][64][64][2];

// Column codes have two bits per row, with the two fixed rows Y first
// (lowest four bits). For an X-only code, omit[c][x] deletes row x.
Supports support[4096];
int ties[256], omit[256][4];
Choices base[16], compatible[4096][16], grow[2][2][64][16];
Choices extension[256][256], ordered[8];

bool good(Supports a) {
    return size(a[0]) >= 2 && size(a[1]) >= 2 && (a[0] & a[1]);
}

bool allowed(Supports a, Supports b) {
    return size(a[0] | b[0]) >= 3 && size(a[1] | b[1]) >= 3
        && size(a[0] & b[1]) != 1 && size(a[1] & b[0]) != 1;
}

void prepare() {
    // Same lexicographic order as itertools.combinations.
    for (int i = 0; i < 6; ++i)
        for (int j = i+1; j < 6; ++j) {
            int k = (1 << i) | (1 << j);
            pair_index[k] = pairs.size();
            pairs.push_back(k);
            for (int l = j+1; l < 6; ++l) {
                int h = k | (1 << l);
                triple_index[h] = trip.size();
                trip.push_back(h);
                members[h] = {i, j, l};
            }
        }
    for (int t = 0; t < 64; ++t)
        for (int h : trip)
            if ((t & h) == t) containing[t] |= 1 << triple_index[h];

    int n;
    if (!(std::cin >> n) || n != patterns) throw std::runtime_error("pattern count");
    for (int z = 0; z < n; ++z) {
        int i, j, k;
        if (!(std::cin >> i >> j >> k) || i < 0 || j < 0 || k < 0 ||
            i >= 64 || j >= 64 || k >= 64 || bad[i][j][k])
            throw std::runtime_error("bad pattern input");
        bad[i][j][k] = bad_two[i][j] = bad_one[i] = true;
        int c = i | (j << 6) | (k << 12);
        for (int t = 0; t < 18; ++t) by_bit[t][has(c, t)].set(z);
    }

    for (int i = 0; i < 64; ++i)
        for (int j = 0; j < 64; ++j)
            for (int k = 0; k < 64; ++k)
                for (int t = 0; t < 2; ++t)
                    for (int a = 0; a < 3; ++a)
                        for (int b = 0; b < 3; ++b)
                            if (a != b && has(i, 2*a+t) && has(j, 2*b+t)
                                && has(k, 2*(3-a-b)+t))
                                ++matching[i][j][k][t];

    for (int c = 0; c < 4096; ++c) {
        for (int j = 0; j < 6; ++j)
            for (int t = 0; t < 2; ++t)
                if (has(c, 2*j+t)) support[c][t] |= 1 << j;
        if (good(support[c])) base[c & 15].add(c >> 4);
    }
    for (int i = 0; i < 4096; ++i)
        if (good(support[i]))
            for (int j = 0; j < 4096; ++j)
                if (good(support[j]) && allowed(support[i], support[j]))
                    compatible[i][j & 15].add(j >> 4);
    for (int z = 0; z < 2; ++z)
        for (int t = 0; t < 2; ++t)
            for (int v = 0; v < 64; ++v)
                for (int j = 0; j < 4096; ++j)
                    if (size(support[j][t] | v) >= 4+z)
                        grow[z][t][v][j & 15].add(j >> 4);

    for (int c = 0; c < 256; ++c) {
        int ok = 0;
        for (int i = 0; i < 3; ++i) {
            int a = (c >> (2*i)) & 3, b = (c >> (2*i+2)) & 3;
            if (a == b) ties[c] |= 1 << i;
            if (a <= b) ok |= 1 << i;
        }
        for (int t = 0; t < 8; ++t)
            if ((t & ok) == t) ordered[t].add(c);
        for (int x = 0; x < 4; ++x) {
            int low = (1 << (2*x)) - 1;
            omit[c][x] = (c & low) | ((c >> 2) & ~low);
        }
    }

    // Three columns admit the required bad subarray after deleting some row.
    for (int i = 0; i < 256; ++i)
        for (int j = 0; j < 256; ++j)
            for (int k = 0; k < 256; ++k)
                for (int x = 0; x < 4; ++x)
                    if (bad[omit[i][x]][omit[j][x]][omit[k][x]]) {
                        extension[i][j].add(k);
                        break;
                    }
}

struct RankThree {
    int complements; // bit D set when B-D is a basis
    Word proper_flats;
};
std::vector<RankThree> matroids;

void list_matroids() {
    int inside[64]{};
    for (int i = 0; i < 64; ++i)
        for (int h : trip)
            if ((h & i) == h) inside[i] |= 1 << triple_index[h];

    for (int v = 1; v < (1 << triples); ++v) {
        bool ok = true;
        int loops = B, complements = 0;
        Word lines = 0;
        for (int p = v; p && ok; p -= first(p)) {
            int h = trip[index_of(p)];
            loops &= ~h;
            complements |= 1 << triple_index[B ^ h];
            for (int t = h; t; t -= first(t)) {
                int k = h ^ first(t), line = B;
                for (int z = B ^ k; z; z -= first(z))
                    if (has(v, triple_index[k | first(z)])) line ^= first(z);
                // Basis exchange fails if a basis lies in this line.
                if (inside[line] & v) { ok = false; break; }
                lines |= Word{1} << line;
            }
        }
        if (!ok) continue;
        Word flats = lines | (Word{1} << loops);
        for (Word a = lines; a; a &= a-1)
            for (Word b = lines; b; b &= b-1)
                flats |= Word{1} << (std::countr_zero(a) & std::countr_zero(b));
        matroids.push_back({complements, flats});
    }
}

// List rank-three matroids with all flats of the rank-two matroid on B.
const std::vector<int>& lifts(int pairs_mask) {
    static std::map<int, std::vector<int>> cache;
    if (cache.contains(pairs_mask)) return cache.at(pairs_mask);
    auto& result = cache[pairs_mask];
    int loops = 0;
    Word flats = 0;
    for (int i = 1; i <= B; i <<= 1) {
        int line = B;
        for (int j = 1; j <= B; j <<= 1)
            if (i != j && has(pairs_mask, pair_index[i | j])) line ^= j;
        if (line == B) loops |= i;
        else flats |= Word{1} << line;
    }
    flats |= Word{1} << loops;
    for (auto [complements, family] : matroids)
        if (!(flats & ~family)) result.push_back(complements);
    return result;
}

// For each omitted row, exclusions mark triples D that cannot be bad.
// They must avoid all requirements of at least one pair of lifts.
struct LiftTest {
    static constexpr int blocks = 1 << (triples-6);
    Word valid[blocks];
    bool unrestricted = false;

    void prepare_for(int p, int q, int restricted) {
        std::fill(valid, valid + blocks, 0);
        const auto& left = lifts(p);
        const auto& right = lifts(q);
        for (int a : left)
            for (int b : right) {
                if (!(a & b & ~restricted)) continue;
                int need = a & b & restricted;
                if (!need) { unrestricted = true; return; }
                int allow = ((1 << triples) - 1) ^ need;
                valid[allow >> 6] |= Word{1} << (allow & 63);
            }
        // Downward closure, first across words then within each word.
        for (int step = 1; step < blocks; step *= 2)
            for (int start = 0; start < blocks; start += 2*step)
                for (int j = start; j < start+step; ++j) valid[j] |= valid[j+step];
        for (Word& w : valid)
            for (int step = 1; step <= 32; step *= 2) {
                Word low = ~Word{0} / ((Word{1} << step) + 1);
                w |= (w >> step) & low;
            }
    }

    bool accepts(int exclusions) const {
        return unrestricted || ((valid[exclusions >> 6] >> (exclusions & 63)) & 1);
    }
};

Word profiles, complete, after_rows, after_triples, survivors;

struct Search {
    Supports fixed[2];              // two rows Y
    int prefix[6]{}, code[6]{};    // Y and X parts of each column
    int serial = 0, nonserial = 0; // pair masks
    int restricted = 0, required = 0; // triple masks, indexed by D
    Supports circuit[64]{}, neighbors[6]{};
    LiftTest test;

    bool set_up(int p, int q, int r, int s, int a, int b) {
        fixed[0] = {p, q};
        fixed[1] = {r, s};
        for (int j = 0; j < 6; ++j) {
            prefix[j] = has(p, j) + 2*has(q, j) + 4*has(r, j) + 8*has(s, j);
            for (int k = 0; k < 6; ++k) if (k != j) {
                int i = pair_index[(1 << j) | (1 << k)];
                if (has(a, i)) neighbors[j][0] |= 1 << k;
                if (has(b, i)) neighbors[j][1] |= 1 << k;
            }
        }
        int visible = (p & q) | (r & s);
        for (int k : pairs)
            if (has(a & b, pair_index[k]))
                ((visible & k) ? serial : nonserial) |= 1 << pair_index[k];
        for (int h : trip) {
            int flag = 1 << triple_index[B ^ h];
            for (int z = h; z; z -= first(z)) {
                int i = pair_index[h ^ first(z)];
                if (has(a, i)) circuit[h][0] |= first(z);
                if (has(b, i)) circuit[h][1] |= first(z);
                if (has(serial, i)) restricted |= flag;
            }
            if ((restricted & flag) && size(circuit[h][0] & circuit[h][1]) == 1)
                required |= flag;
        }
        test.prepare_for(a, b, restricted);
        return test.accepts(0);
    }

    // Degree-one pivot and single-column consequences of the triple tests.
    bool column_ok(int j, int c) const {
        auto [p, q] = support[c];
        int visible = p & q;
        if (visible && (size(p) == 1 || size(q) == 1)) {
            bool found = false;
            for (int k : pairs)
                if (has(nonserial, pair_index[k]) && !has(k, j)) found = true;
            if (!found) return false;
        }
        for (int x = 0; x < 4; ++x) {
            bool found = false;
            for (int h : trip) {
                auto [u, v] = circuit[h];
                if (!u || !v || has(restricted, triple_index[B ^ h])) continue;
                if (has(h, j) && size(visible & ~(1 << x)) == 1) continue;
                if (u == (1 << j) && !has(p, x)) continue;
                if (v == (1 << j) && !has(q, x)) continue;
                found = true;
                break;
            }
            if (!found) return false;
        }
        return true;
    }

    bool check_triples(const Supports (&row)[4]) const {
        int covered = 0;
        for (int x = 0; x < 4; ++x) {
            int reachable = 0;
            for (int h : trip) {
                int d = B ^ h;
                auto [u, v, w] = members[d];
                int i = omit[code[u]][x];
                int j = omit[code[v]][x];
                int k = omit[code[w]][x];
                int a = size(circuit[h][0] & row[x][0]);
                int b = size(circuit[h][1] & row[x][1]);
                // The complementary matching uses the opposite bit.
                int m = matching[i][j][k][1], n = matching[i][j][k][0];
                if ((a == 0 && m == 1) || (a == 1 && m == 0)
                    || (b == 0 && n == 1) || (b == 1 && n == 0)) return false;
                if (!a || !b || !m || !n) continue;
                if (!has(restricted, triple_index[d])) reachable |= d;
                else if (bad[i][j][k]) covered |= 1 << triple_index[d];
                else if ((a == 1 || m == 1) && (b == 1 || n == 1)) return false;
            }
            if (!reachable) return false;
            for (int j = 0; j < 6; ++j) {
                auto [p, q] = support[omit[code[j]][x]];
                if (size(p & q) == 1 && !has(reachable, j)) return false;
            }
        }
        return !(required & ~covered);
    }

    // After exchanging x and j, forced bits of the remaining three columns
    // and rows must be consistent with at least one bad pattern.
    bool after_pivot(int remaining, int x, int j) const {
        std::bitset<patterns> possible;
        possible.set();
        int pos = 0;
        for (int z = remaining; z; z -= first(z)) {
            int k = index_of(z);
            for (int i = 0; i < 4; ++i) if (i != x)
                for (int t = 0; t < 2; ++t, ++pos) {
                    int m = has(code[k], 2*i+t)
                        + (has(code[k], 2*x+t) && has(code[j], 2*i+t));
                    if (m <= 1) possible &= by_bit[pos][m];
                }
        }
        return possible.any();
    }

    void check() const {
        ++complete;
        Supports row[4]{};
        for (int j = 0; j < 6; ++j)
            for (int x = 0; x < 4; ++x)
                for (int t = 0; t < 2; ++t)
                    row[x][t] |= int(has(code[j], 2*x+t)) << j;
        for (int x = 0; x < 4; ++x) {
            if (!good(row[x])) return;
            for (auto [u, v] : neighbors)
                if (size(row[x][0] & v) == 1 || size(row[x][1] & u) == 1) return;
            for (auto y : fixed) if (!allowed(row[x], y)) return;
            for (int i = 0; i < x; ++i) if (!allowed(row[x], row[i])) return;
        }
        ++after_rows;
        if (!check_triples(row)) return;
        ++after_triples;
        for (int k : pairs) if (has(serial, pair_index[k]))
            for (int z = B ^ k; z; z -= first(z)) {
                int j = index_of(z);
                for (int x = 0; x < 4; ++x)
                    if (((code[j] >> (2*x)) & 3) == 3
                        && !after_pivot(B ^ k ^ first(z), x, j)) return;
            }
        ++survivors;
    }

    // Update the exclusions for each omitted row after choosing column j.
    bool possible(int past, int j, Four& exclude) const {
        if (test.unrestricted) return true;
        for (int x = 0; x < 4; ++x) {
            int a = omit[code[j]][x];
            if (!bad_one[a]) exclude[x] |= containing[1 << j];
            else for (int t = past; t; t -= first(t)) {
                int b = omit[code[index_of(t)]][x];
                int pair = (1 << j) | first(t);
                if (!bad_two[a][b]) exclude[x] |= containing[pair];
                else for (int u = t ^ first(t); u; u -= first(u)) {
                    int c = omit[code[index_of(u)]][x];
                    if (!bad[a][b][c]) exclude[x] |= containing[pair | first(u)];
                }
            }
            if (!test.accepts(exclude[x])) return false;
        }
        return true;
    }

    int full(int j) const { return (code[j] << 4) | prefix[j]; }

    // Enforce constraints with the new column j on the remaining domains.
    bool update(int past, int j, const Domains& options, Domains& next) const {
        int c = full(j);
        for (int z = B ^ past ^ (1 << j); z; z -= first(z)) {
            int k = index_of(z), y = prefix[k];
            Choices allowed_k = options[k];
            allowed_k.keep(compatible[c][y]);
            for (int t = past; t && allowed_k.any(); t -= first(t)) {
                int u = index_of(t);
                if (has(required, triple_index[(1 << j) | (1 << k) | first(t)]))
                    allowed_k.keep(extension[code[j]][code[u]]);
                for (int bit = 0; bit < 2; ++bit) {
                    int v = support[c][bit] | support[full(u)][bit];
                    allowed_k.keep(grow[0][bit][v][y]);
                    for (int w = t ^ first(t); w; w -= first(w)) {
                        int h = v | support[full(index_of(w))][bit];
                        allowed_k.keep(grow[1][bit][h][y]);
                    }
                }
            }
            if (!allowed_k.any()) return false;
            next[k] = allowed_k;
        }
        return true;
    }

    void visit(int past, int tied, const Domains& options, Four excluded) {
        // Choose by domain size before imposing the row sorting constraint.
        int j = 0, best = 257;
        for (int z = B ^ past; z; z -= first(z)) {
            int k = index_of(z), n = options[k].count();
            if (n < best) { j = k; best = n; }
        }
        Choices choices = options[j];
        choices.keep(ordered[tied]);
        while (choices.any()) {
            code[j] = choices.pop();
            Four omit_bad = excluded;
            if (!possible(past, j, omit_bad)) continue;
            int now = past | (1 << j);
            if (now == B) { check(); continue; }
            Domains next;
            if (update(past, j, options, next))
                visit(now, tied & ties[code[j]], next, omit_bad);
        }
    }

    void run() {
        Domains options;
        for (int j = 0; j < 6; ++j) {
            Choices pool = base[prefix[j]];
            while (pool.any()) {
                int c = pool.pop();
                if (column_ok(j, c)) options[j].add(c);
            }
            if (!options[j].any()) return;
        }
        visit(0, 7, options, Four{});
    }
};
} // namespace

int main() {
    prepare();
    list_matroids();
    int p;
    while (std::cin >> p && p >= 0) {
        int q, r, s, a, b;
        if (!(std::cin >> q >> r >> s >> a >> b) ||
            p > 63 || q < 0 || q > 63 || r < 0 || r > 63 || s < 0 || s > 63 ||
            a < 0 || a >= (1 << 15) || b < 0 || b >= (1 << 15))
            throw std::runtime_error("invalid profile");
        ++profiles;
        Search search;
        if (search.set_up(p, q, r, s, a, b)) search.run();
    }
    Word count;
    if (!std::cin || p != -1 || !(std::cin >> count) || count != profiles)
        throw std::runtime_error("incomplete input");
    std::cout << "Rank-three matroids " << matroids.size() << '\n'
              << "Projection profiles " << profiles << '\n'
              << "Complete arrays " << complete << '\n'
              << "After row tests " << after_rows << '\n'
              << "After triple tests " << after_triples << '\n'
              << "Survivors " << survivors << '\n';
    return survivors != 0;
}
