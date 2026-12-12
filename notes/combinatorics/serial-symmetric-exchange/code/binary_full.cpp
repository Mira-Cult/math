// Binary rank-seven one-sided cuts and dense rank-eight first exchanges.
// Compile with -O3 -std=c++20. No input files.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using Word = unsigned;
Word first(Word x) { return x & -x; }
int index(Word x) { return std::countr_zero(x); }

template<int n>
struct Check {
    using Matrix = std::array<Word, n>;
    static constexpr Word all = (1u << n)-1;
    std::uint64_t complete, eligible, tested, paths;
    int weight[all+1]{};
    std::array<std::vector<Word>, all+1> choices;
    std::vector<Word> cuts;

    Matrix transpose(const Matrix& m) {
        Matrix t{};
        for (int i = 0; i < n; ++i)
            for (Word z = m[i]; z; z -= first(z))
                t[index(z)] |= 1u << i;
        return t;
    }

    bool inverse(Matrix a, Matrix& q) {
        for (int i = 0; i < n; ++i) q[i] = 1u << i;
        for (int i = 0; i < n; ++i) {
            Word b = 1u << i;
            int j = i;
            while (j < n && !(a[j] & b)) ++j;
            if (j == n) return false;
            std::swap(a[i], a[j]);
            std::swap(q[i], q[j]);
            for (j = 0; j < n; ++j) if (j != i && (a[j] & b)) {
                a[j] ^= a[i];
                q[j] ^= q[i];
            }
        }
        return true;
    }

    // Histogram of row weights in base sixteen, lightest rows first.
    std::uint64_t histogram(const Matrix& a) {
        std::uint64_t value = 0;
        for (Word x : a) value += std::uint64_t{1} << (4*(n-weight[x]));
        return value;
    }

    bool seen_row[all+1], seen_column[all+1];
    Matrix row_labels, column_labels;

    void note(bool transposed) {
        auto& rows = transposed ? seen_column : seen_row;
        auto& cols = transposed ? seen_row : seen_column;
        Word r = 0, c = 0;
        for (int k = 0; k < n; ++k) {
            r |= row_labels[k];
            c |= column_labels[k];
            rows[r] = rows[all ^ r] = true;
            cols[c] = cols[all ^ c] = true;
        }
    }

    // Columns used earlier have been cleared on the rows in avail.
    // Until the prescription is exhausted the next row must lie in cut.
    template<int depth>
    bool path(const Matrix& p, const Matrix& q, Word avail, Word cut) {
        for (Word rows = cut ? cut : avail; rows; rows -= first(rows)) {
            int i = index(rows);
            for (Word cols = p[i] & q[i]; cols; cols -= first(cols)) {
                Word c = first(cols);
                if constexpr (depth+1 < n) {
                    Matrix a = p, b = q;
                    Word u = avail ^ (1u << i);
                    for (Word z = u; z; z -= first(z)) {
                        int j = index(z);
                        if (a[j] & c) a[j] ^= p[i];
                        if (b[j] & c) b[j] ^= q[i];
                    }
                    if (!path<depth+1>(a, b, u, cut & u)) continue;
                }
                row_labels[depth] = 1u << i;
                column_labels[depth] = c;
                return true;
            }
        }
        return false;
    }

    void cover(const Matrix& p, const Matrix& q, bool transposed) {
        auto& seen = transposed ? seen_column : seen_row;
        for (Word t : cuts) if (!seen[t]) {
            ++paths;
            if (!path<0>(p, q, all, t))
                throw std::runtime_error("Missing prescribed cut");
            note(transposed);
        }
    }

    void check(const Matrix& p) {
        ++complete;
        Matrix inv{};
        if (!inverse(p, inv)) return;
        ++eligible;
        Matrix t = transpose(p), q = transpose(inv);
        auto u = histogram(p);
        if (histogram(t) > u || histogram(q) > u || histogram(inv) > u) return;
        ++tested;
        std::fill_n(seen_row, all+1, false);
        std::fill_n(seen_column, all+1, false);
        cover(p, q, false);
        cover(t, inv, true);
    }

    // Rows ordered by (weight, binary word). Columns ordered from high to
    // low bit by their successive prefixes. A tie joins adjacent columns.
    void enumerate(Matrix& m, int d, Word ties) {
        if (d == n) {
            check(m);
            return;
        }
        for (Word r : choices[ties]) {
            if (d && weight[r] < weight[m[d-1]]) continue;
            if (d && weight[r] == weight[m[d-1]] && r <= m[d-1]) continue;
            m[d] = r;
            enumerate(m, d+1, ties & ~(r ^ (r >> 1)));
        }
    }

    void run() {
        for (Word i = 1; i <= all; ++i) weight[i] = std::popcount(i);
        constexpr int low = n == 7 ? 2 : 5;
        for (int t = n == 7 ? 3 : 1; t; --t)
            for (Word i = 1; i <= all; ++i)
                if (weight[i] == t) cuts.push_back(i);
        for (Word s = 0; s <= all; ++s)
            for (Word i = 1; i <= all; ++i)
                if (weight[i] >= low && !((i >> 1) & ~i & s)) choices[s].push_back(i);
        std::cout << "rank " << n << "\nfirst complete invertible tested paths\n";
        for (int w = low; w <= n; ++w) {
            Matrix m{};
            m[0] = (1u << w)-1;
            complete = eligible = tested = paths = 0;
            enumerate(m, 1, (all >> 1) & ~(m[0] ^ (m[0] >> 1)));
            std::cout << w << ' ' << complete << ' ' << eligible << ' '
                      << tested << ' ' << paths << std::endl;
        }
    }
};
}  // namespace

int main() {
    Check<7>{}.run();
    Check<8>{}.run();
}
