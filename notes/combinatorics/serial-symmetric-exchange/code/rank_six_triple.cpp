// A prescribed triple in a full rank-six exchange.
// Compile with -O3 -std=c++20. No input.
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
using Three = std::array<int, 3>;
using Six = std::array<int, 6>;
constexpr int B = 63;
constexpr int count = 2053;    // rank-three matroids on B
constexpr int perms = 720;

int size(int a) { return std::popcount(unsigned(a)); }
int first(int a) { return a & -a; }
int index_of(int a) { return std::countr_zero(unsigned(a)); }
bool has(int a, int i) { return (a >> i) & 1; }

// A set of triples on B is represented by a 20-bit mask.
std::vector<int> triples;
int bit[64];
Three members[64];

int dual(int family) {
    int result = 0;
    for (int t = family; t; t -= first(t))
        result |= bit[B ^ triples[index_of(t)]];
    return result;
}

struct Matroid {
    int bases, loops, dual_id;
    Word flats, low;   // proper flats and sets of rank at most one
};
std::vector<Matroid> mat;

void list_matroids() {
    for (int i = 0; i < 6; ++i)
        for (int j = i+1; j < 6; ++j)
            for (int k = j+1; k < 6; ++k) {
                int h = (1 << i) | (1 << j) | (1 << k);
                members[h] = {i, j, k};
                bit[h] = 1 << triples.size();
                triples.push_back(h);
            }
    int inside[64]{};
    for (int i = 0; i < 64; ++i)
        for (int h : triples)
            if ((h & i) == h) inside[i] |= bit[h];

    std::map<int, int> id;
    for (int v = 1; v < (1 << 20); ++v) {
        int loops = B;
        Word lines = 0;
        bool valid = true;
        for (int z = v; z && valid; z -= first(z)) {
            int h = triples[index_of(z)];
            loops &= ~h;
            for (int t = h; t; t -= first(t)) {
                int k = h ^ first(t), line = B;
                for (int a = B ^ k; a; a -= first(a))
                    if (v & bit[k | first(a)]) line ^= first(a);
                // The basis exchange axiom fails exactly when some such
                // set of unavailable replacements contains a basis.
                if (v & inside[line]) { valid = false; break; }
                lines |= Word{1} << line;
            }
        }
        if (!valid) continue;
        Word flats = lines | (Word{1} << loops), low = 0;
        for (Word a = lines; a; a &= a-1)
            for (Word b = lines; b; b &= b-1)
                flats |= Word{1} << (std::countr_zero(a) & std::countr_zero(b));
        for (int s = 0; s < 64; ++s) {
            bool small = true;
            for (int h : triples)
                if ((v & bit[h]) && size(s & h) >= 2) small = false;
            if (small) low |= Word{1} << s;
        }
        id[v] = mat.size();
        mat.push_back({v, loops, -1, flats, low});
    }
    if (mat.size() != count) throw std::logic_error("matroid count");
    for (Matroid& m : mat) m.dual_id = id.at(dual(m.bases));
}

// Each three-entry column is encoded with two bits per row.
bool bad[64][64][64];
std::vector<Three> representatives;
struct Graphs { int forward, reverse; };

Three canonical(Three columns) {
    Three result = columns, order{0, 1, 2};
    do {
        for (int flip = 0; flip < 2; ++flip) {
            Three image{};
            for (int j = 0; j < 3; ++j)
                for (int i = 0; i < 3; ++i)
                    for (int b = 0; b < 2; ++b)
                        if (has(columns[j], 2*order[i]+b))
                            image[j] |= 1 << (2*i+(b ^ flip));
            std::sort(image.begin(), image.end());
            result = std::min(result, image);
        }
    } while (std::next_permutation(order.begin(), order.end()));
    return result;
}

void list_patterns() {
    std::vector<Graphs> graphs;
    for (auto m : mat) if ((m.bases & bit[7]) && (m.bases & bit[56])) {
        Graphs g{};
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j) {
                int pair = (1 << i) | (1 << (j+3));
                if (m.bases & bit[7 ^ pair]) g.forward |= 1 << (3*j+i);
                if (m.bases & bit[56 ^ pair]) g.reverse |= 1 << (3*j+i);
            }
        graphs.push_back(g);
    }
    int n = 0;
    for (auto p : graphs)
        for (auto q : graphs) {
            bool serial = false;
            for (int a = p.forward & q.forward; a; a -= first(a))
                for (int b = p.reverse & q.reverse; b; b -= first(b))
                    if (index_of(a)/3 != index_of(b)/3 &&
                        index_of(a)%3 != index_of(b)%3) serial = true;
            if (serial) continue;
            Three c{};
            for (int z = 0; z < 9; ++z)
                c[z/3] |= (has(p.forward, z) + 2*has(q.forward, z)) << (2*(z%3));
            if (bad[c[0]][c[1]][c[2]]) continue;
            bad[c[0]][c[1]][c[2]] = true;
            ++n;
            if (canonical(c) == c) representatives.push_back(c);
        }
    std::cout << "Matroids " << mat.size() << ", two given bases " << graphs.size()
              << ", bad patterns " << n << ", orbits " << representatives.size() << '\n';
}

// Permutations of B act on subsets, triples and labeled matroids.
int perm[perms][64], perm_bit[perms][20], inverse[perms];
int image[perms][count];

int transform(int mask, int p) {
    int v = 0;
    for (int z = mask; z; z -= first(z)) v |= perm_bit[p][index_of(z)];
    return v;
}

struct Label { int id, p; };   // id one-based, p takes the pair to its representative
Label label[count][count];

struct Record {
    Three rows;    // low six bits P, high six bits Q
    int bad_mask;  // among common bases
};
struct Rotation { int p; bool flip; };

struct Class {
    int a, b, common;
    std::vector<int> automorphisms, maximal, needs;
    std::vector<Rotation> rotations;
    std::vector<Record> records;
};
std::vector<Class> classes;

void classify() {
    std::map<int, int> id;
    for (int i = 0; i < count; ++i) id[mat[i].bases] = i;
    Six order{0, 1, 2, 3, 4, 5};
    int p = 0;
    do {
        for (int s = 0; s < 64; ++s)
            for (int i = 0; i < 6; ++i)
                if (has(s, i)) perm[p][s] |= 1 << order[i];
        for (int j = 0; j < 20; ++j)
            perm_bit[p][j] = bit[perm[p][triples[j]]];
        for (int i = 0; i < count; ++i)
            image[p][i] = id.at(transform(mat[i].bases, p));
        ++p;
    } while (std::next_permutation(order.begin(), order.end()));
    for (int i = 0; i < perms; ++i)
        for (int j = 0; j < perms; ++j) {
            bool ok = true;
            for (int s = 1; s <= B; s *= 2)
                if (perm[i][perm[j][s]] != s) ok = false;
            if (ok) inverse[i] = j;
        }

    for (int a = 0; a < count; ++a)
        for (int b = a; b < count; ++b) if (!label[a][b].id) {
            Class g{};
            g.a = a;
            g.b = b;
            g.common = mat[a].bases & mat[b].bases;
            for (int i = 0; i < perms; ++i) {
                int u = image[i][a], v = image[i][b];
                if (u > v) std::swap(u, v);
                if (u == a && v == b) g.automorphisms.push_back(i);
                label[u][v] = label[v][u] = {int(classes.size())+1, inverse[i]};
            }
            classes.push_back(g);
        }
}

// Cache candidates for the rank-three projection of each one-bit half.
std::vector<int> cache[1 << 18];
bool known[1 << 18];

const std::vector<int>& candidates(int packed) {
    auto& result = cache[packed];
    if (known[packed]) return result;
    known[packed] = true;
    int a = packed & B, b = (packed >> 6) & B, c = packed >> 12;
    int loops = B ^ (a | b | c);
    auto zero_set = [](int z) { return Word{1} << (B ^ z); };
    Word flats = zero_set(a) | zero_set(b) | zero_set(c);
    Word low = zero_set(a | b) | zero_set(b | c) | zero_set(c | a);
    int allow = 0, force = bit[7];   // first three columns are a basis
    for (int h : triples) {
        int n = 0;
        for (int z = h & a; z; z -= first(z)) {
            int pair = h ^ first(z), i = first(pair), j = pair ^ i;
            n += bool(b & i) && bool(c & j);
            n += bool(c & i) && bool(b & j);
        }
        if (n) allow |= bit[h];
        if (n == 1) force |= bit[h];
    }
    for (int i = 0; i < count; ++i) {
        const auto& m = mat[i];
        if (m.loops == loops && !(flats & ~m.flats) && !(low & ~m.low)
            && !(force & ~m.bases) && !(m.bases & ~allow)) result.push_back(i);
    }
    return result;
}

bool good(int p, int q) {
    return size(p) >= 2 && size(q) >= 2 && (p & q);
}
bool allowed(int p, int q, int r, int s) {
    return size(p | r) >= 3 && size(q | s) >= 3
        && size(p & s) != 1 && size(q & r) != 1;
}

bool insert_maximal(std::vector<int>& masks, int v) {
    for (int s : masks) if (!(v & ~s)) return false;
    std::erase_if(masks, [v](int s) { return !(s & ~v); });
    masks.push_back(v);
    return true;
}

Three move_rows(Three rows, int p, bool flip) {
    for (int& row : rows) {
        int a = perm[p][row & B], b = perm[p][row >> 6];
        if (flip) std::swap(a, b);
        row = a | (b << 6);
    }
    std::sort(rows.begin(), rows.end());
    return rows;
}

Word templates, assignments;

void half(Six c, bool store) {
    Three rows{};
    int left = 0, right = 0;
    for (int i = 0; i < 3; ++i) {
        int a = 0, b = 0;
        for (int j = 0; j < 6; ++j) {
            if (has(c[j], 2*i)) a |= 1 << j;
            if (has(c[j], 2*i+1)) b |= 1 << j;
        }
        if (!good(a, b)) return;
        for (int k = 0; k < i; ++k)
            if (!allowed(a, b, rows[k] & B, rows[k] >> 6)) return;
        rows[i] = a | (b << 6);
        left |= a << (6*i);
        right |= b << (6*i);
    }
    const auto& A = candidates(left);
    const auto& C = candidates(right);
    if (!store) { ++templates; assignments += A.size()*C.size(); }
    int mask = 0;
    for (int h : triples) {
        auto [i, j, k] = members[h];
        if (bad[c[i]][c[j]][c[k]]) mask |= bit[h];
    }

    for (int a : A)
        for (int b : C) {
            auto [id, p] = label[a][b];
            auto& g = classes[id-1];
            if (store && g.needs.empty()) continue;
            int v = transform(mask, p) & g.common;
            if (!store) {
                if (insert_maximal(g.maximal, v))
                    for (int t : g.automorphisms) insert_maximal(g.maximal, transform(v, t));
            } else {
                for (int need : g.needs)
                    if (!(need & ~v)) {
                        bool flip = image[p][a] != g.a;
                        g.records.push_back({move_rows(rows, p, flip), v});
                        break;
                    }
            }
        }
}

void enumerate_halves(bool store) {
    for (auto [a, b, c] : representatives)
        for (int i = 0; i < 64; ++i)
            for (int j = i; j < 64; ++j)
                for (int k = j; k < 64; ++k) half({a, b, c, i, j, k}, store);
}

int partner(const Class& g) {
    return label[mat[g.b].dual_id][mat[g.a].dual_id].id - 1;
}

void requirements() {
    for (auto& g : classes) {
        if (size(g.common) < 2 || g.maximal.empty()) continue;
        // The other half has the two duals in opposite order.
        int a = mat[g.b].dual_id, b = mat[g.a].dual_id;
        auto [id, p] = label[a][b];
        const auto& f = classes[id-1];
        for (int u : f.maximal) {
            int need = g.common & ~transform(dual(u), inverse[p]);
            for (int v : g.maximal)
                if (!(need & ~v)) { g.needs.push_back(need); break; }
        }
        if (g.needs.empty()) continue;
        // All ways to align an actual partner, including interchanging bits.
        for (int t = 0; t < perms; ++t) {
            if (image[t][f.a] == a && image[t][f.b] == b) g.rotations.push_back({t, false});
            if (image[t][f.a] == b && image[t][f.b] == a) g.rotations.push_back({t, true});
        }
    }
}

bool special(Three rows) {
    int seen = 0;
    bool flip = (rows[0] & B) != B;
    for (int row : rows) {
        int a = row & B, b = row >> 6;
        if (flip) std::swap(a, b);
        if (a != B || size(b) != 2) return false;
        seen |= b;
    }
    return seen == B;
}

Word comparisons, covered, cross_rows, columns, remaining, exceptions;

void check(Three x, Three y, int bad_x, int bad_y) {
    ++covered;
    for (int a : x)
        for (int b : y)
            if (!allowed(a & B, a >> 6, b & B, b >> 6)) return;
    ++cross_rows;
    Six p{}, q{};
    for (int j = 0; j < 6; ++j) {
        for (int i = 0; i < 6; ++i) {
            int row = i < 3 ? x[i] : y[i-3];
            if (has(row, j)) p[j] |= 1 << i;
            if (has(row, j+6)) q[j] |= 1 << i;
        }
        if (!good(p[j], q[j])) return;
        for (int i = 0; i < j; ++i)
            if (!allowed(p[i], q[i], p[j], q[j])) return;
    }
    ++columns;
    // bad_y is indexed by complements, in the same coordinates as bad_x.
    int usable_x = 0, usable_y = 0;
    for (int h : triples) {
        if (bad_y & bit[h]) usable_x |= h;
        if (bad_x & bit[h]) usable_y |= B ^ h;
    }
    for (int j = 0; j < 6; ++j) {
        int visible = p[j] & q[j];
        if (size(visible & 7) == 1 && !has(usable_x, j)) return;
        if (size(visible & 56) == 1 && !has(usable_y, j)) return;
    }
    ++remaining;
    if (!special(x) || !special(y)) ++exceptions;
}

void join() {
    Word records = 0;
    for (auto& g : classes) {
        auto& r = g.records;
        std::sort(r.begin(), r.end(),
                  [](const Record& a, const Record& b) { return a.rows < b.rows; });
        r.erase(std::unique(r.begin(), r.end(),
                  [](const Record& a, const Record& b) { return a.rows == b.rows; }), r.end());
        records += r.size();
    }
    std::cout << "Classes " << classes.size() << ", records " << records << '\n';
    for (int i = 0; i < int(classes.size()); ++i) {
        const auto& g = classes[i];
        int j = partner(g);
        if (i > j || g.records.empty()) continue;
        const auto& f = classes[j];
        for (auto [p, flip] : g.rotations)
            for (const auto& y : f.records) {
                int bad_y = dual(transform(y.bad_mask, p));
                Three moved = move_rows(y.rows, p, flip);
                for (const auto& x : g.records) {
                    ++comparisons;
                    if (!(g.common & ~(x.bad_mask | bad_y)))
                        check(x.rows, moved, x.bad_mask, bad_y);
                }
            }
    }
}
} // namespace

int main() {
    list_matroids();
    list_patterns();
    classify();
    enumerate_halves(false);
    std::cout << "Half arrays " << templates << ", assignments " << assignments << '\n';
    requirements();
    enumerate_halves(true);
    join();
    std::cout << "Comparisons " << comparisons << ", covering " << covered
              << ", row tests " << cross_rows << ", column tests " << columns << '\n'
              << "Remaining " << remaining << ", exceptions " << exceptions << '\n';
    return exceptions != 0;
}
