// Exhaustive binary prescribed-last check in ranks six and seven.
// Compile with c++ -O3 -std=c++20 binary_last.cpp -o binary_last
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>

namespace {
using Row = unsigned;
using Matrix = std::array<Row, 7>;

int n;
Row end_mask;
std::uint64_t complete, tested;

Matrix transpose(const Matrix& m) {
    Matrix t{};
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            t[i] |= ((m[j] >> i) & 1u) << j;
    return t;
}

bool inverse(Matrix m, Matrix& inv) {
    for (int i = 0; i < n; ++i)
        inv[i] = 1u << i;
    for (int i = 0; i < n; ++i) {
        int j = i;
        while (j < n && !(m[j] & (1u << i))) ++j;
        if (j == n) return false;
        std::swap(m[i], m[j]);
        std::swap(inv[i], inv[j]);
        for (int k = 0; k < n; ++k) {
            if (k == i || !(m[k] & (1u << i))) continue;
            m[k] ^= m[i];
            inv[k] ^= inv[i];
        }
    }
    return true;
}

// Remove pivot row i and clear the pivot column b in every remaining row.
// Previously cleared columns stay zero. Only the first k rows are active.
Matrix pivot(const Matrix& m, int k, int i, Row b) {
    Matrix out{};
    for (int j = 0; j < k; ++j)
        if (j != i)
            out[j - (j > i)] = m[j] ^ ((m[j] & b) ? m[i] : 0u);
    return out;
}

bool path(const Matrix& p, const Matrix& q, int k) {
    if (k == 0) return true;
    for (int i = 0; i < k; ++i)
        for (Row z = p[i] & q[i]; z; z &= z - 1) {
            Row b = z & -z;
            if (path(pivot(p, k, i, b), pivot(q, k, i, b), k - 1))
                return true;
        }
    return false;
}

void check_first(const Matrix& p, const Matrix& q) {
    Row rows = 0, columns = 0;
    for (int i = 0; i < n; ++i)
        for (Row z = p[i] & q[i]; z; z &= z - 1) {
            Row b = z & -z;
            if ((rows & (1u << i)) && (columns & b)) continue;
            if (path(pivot(p, n, i, b), pivot(q, n, i, b), n - 1)) {
                rows |= 1u << i;
                columns |= b;
            }
        }
    if (rows != end_mask || columns != end_mask)
        throw std::runtime_error("Missing prescribed first occurrence");
}

bool eligible(const Matrix& m) {
    for (int i = 0; i < n; ++i) {
        if (std::popcount(m[i]) < 3) return false;
        for (int j = 0; j < i; ++j)
            if (std::popcount(m[i] ^ m[j]) < 2) return false;
    }
    return true;
}

void check(const Matrix& m) {
    if (!eligible(transpose(m))) return;
    ++complete;
    Matrix inv{};
    if (!inverse(m, inv)) return;
    Matrix dual = transpose(inv);
    ++tested;
    check_first(m, dual);
}

// A tie bit in position j means columns j+1,j have equal prefixes.
// From high bits to low bits, each still-tied run must be nondecreasing.
void search(Matrix& m, int depth, Row ties) {
    if (depth == n) {
        check(m);
        return;
    }
    if (depth >= 7) throw std::logic_error("Rank exceeds storage");
    Row begin = depth ? m[depth - 1] + 1 : 0;
    for (Row r = begin; r <= end_mask; ++r) {
        if (std::popcount(r) < 3 || ((r >> 1) & ~r & ties)) continue;
        bool ok = true;
        for (int j = 0; j < depth; ++j)
            if (std::popcount(r ^ m[j]) < 2) ok = false;
        if (!ok) continue;
        m[depth] = r;
        search(m, depth + 1, ties & ~(r ^ (r >> 1)));
    }
}
}  // namespace

int main() {
    std::cout << "rank complete tested\n";
    for (n = 6; n <= 7; ++n) {
        complete = tested = 0;
        end_mask = (1u << n) - 1;
        Matrix m{};
        search(m, 0, end_mask >> 1);
        std::cout << n << ' ' << complete << ' ' << tested << '\n';
    }
}
