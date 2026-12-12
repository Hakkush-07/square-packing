// Simplex bounds for dimension seven. See arithmetic.md and Hosono-MIT-LICENSE
// for the mathematical argument and attribution to H. Hosono (wand125).

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string_view>

namespace {
using Int = std::int64_t;
using Wide = __int128;
constexpr int n = 7, pairs = n * (n - 1) / 2;
constexpr int maxDepth = 44;
constexpr Int grid = 2520;
constexpr Int D = grid << maxDepth;       // Exact simplex coordinates
constexpr Int S = 1'000'000'000;          // Outward-rounded interval units
constexpr Int factor = 1011 * (S / 1000);
using Point = std::array<Int, n>;

// Division only occurs on nonnegative values. All checks remain enabled
// when compiled with NDEBUG.
inline Int divide(Wide numerator, Int denominator, bool roundUp) {
    if (numerator < 0 || denominator <= 0) throw std::runtime_error("invalid quotient");
    const Wide result = (numerator + (roundUp ? denominator - 1 : 0)) / denominator;
    if (result > 100 * S) throw std::runtime_error("quotient outside arithmetic bounds");
    return static_cast<Int>(result);
}

inline Int down(Int a, Int b) { return divide(Wide(a) * b, S, false); }
inline Int up(Int a, Int b) { return divide(Wide(a) * b, S, true); }

// The floating-point seed is only a hint. Both stopping tests are exact.
Int root(Int a) {
    if (a < 0 || a > 2 * S) throw std::runtime_error("invalid radicand");
    const Int m = a * S;
    const double seed = std::sqrt(static_cast<double>(m));
    if (!(0 <= seed && seed <= 2 * S)) throw std::runtime_error("invalid root estimate");
    Int r = static_cast<Int>(seed);
    while (r * r > m) --r;
    while ((r + 1) * (r + 1) <= m) ++r;
    return r;
}

struct Interval {
    Int lo = 0, hi = 0;
    Int width() const { return hi - lo; }
    void include(Interval b) {
        lo = std::min(lo, b.lo);
        hi = std::max(hi, b.hi);
    }
};

Interval scaled(Int p) {
    return {divide(Wide(p) * S, D, false), divide(Wide(p) * S, D, true)};
}

Interval sqrtInterval(Interval a) { return {root(a.lo), root(a.hi) + 1}; }
Interval multiply(Interval a, Interval b) { return {down(a.lo, b.lo), up(a.hi, b.hi)}; }
Interval operator+(Interval a, Interval b) { return {a.lo + b.lo, a.hi + b.hi}; }

// uv/(u+v) increases in each coordinate, including the extension by 0.
Int harmonic(Int u, Int v, bool roundUp) {
    return u + v == 0 ? 0 : divide(Wide(u) * v, u + v, roundUp);
}

const Interval sqrt2 = sqrtInterval({2 * S, 2 * S});
const Interval invSqrt7 = sqrtInterval({S / 7, S / 7 + 1});
const Interval sqrt12over7 = sqrtInterval({12 * S / 7, 12 * S / 7 + 1});

struct Vertex {
    Point exact;
    std::array<Interval, n> p, x;
    std::array<Interval, pairs> h, f;
    Interval alpha, m;
    Int Q, G;  // Lower bounds

    explicit Vertex(const Point& point) : exact(point) {
        std::array<Int, pairs> products;
        Int sum = 0, tail = 0, pairSum = 0;
        int k = 0;
        for (int i = 0; i < n; ++i) {
            if (point[i] < 0 || point[i] > 5 * D / 6 || (i && point[i] > point[i - 1]))
                throw std::runtime_error("vertex outside ordered region");
            sum += point[i];
            p[i] = scaled(point[i]);
            x[i] = sqrtInterval(p[i]);
            if (i > 0) {
                tail += x[i].hi;
                m = m + multiply(p[i], x[i]);
            }
            for (int j = 0; j < i; ++j, ++k) {
                products[k] = down(p[i].lo, p[j].lo);
                h[k] = p[i] + p[j];
                f[k] = sqrtInterval({harmonic(p[i].lo, p[j].lo, false),
                                     harmonic(p[i].hi, p[j].hi, true)});
                pairSum += down(h[k].lo, f[k].lo);
            }
        }
        if (sum != D) throw std::runtime_error("vertex is not a probability vector");

        std::sort(products.begin(), products.end());
        Int R = 0;
        for (int i = 0; i < pairs - (n - 1); ++i) R += products[i];

        const Interval z = multiply(x[0], invSqrt7);
        const Interval b{S - p[0].hi, S - p[0].lo};
        alpha = {divide(Wide(S - z.hi) * S, b.hi, false),
                 divide(Wide(S - z.lo) * S, b.lo, true)};
        Q = 2 * S - 2 * x[0].hi - up(2 * S - sqrt2.lo, tail)
            + down(sqrt12over7.lo, down(x[0].lo, root(b.lo)))
            - up(sqrt2.hi, up(alpha.hi, m.hi)) + R;
        G = 2 * pairSum - 2 * up(factor, tail + x[0].hi - S);
    }
};

using Simplex = std::array<const Vertex*, n>;

// A range over the seven vertices encloses the variation used in each
// covariance estimate. It need not enclose all interior function values.
template <typename Term>
Interval range(const Simplex& simplex, Term term) {
    Interval result = term(*simplex[0]);
    for (int i = 1; i < n; ++i) result.include(term(*simplex[i]));
    return result;
}

struct Search {
    Int nodes = 0, spectral = 0, quadratic = 0;
    int depth = 0;

    bool covered(const Simplex& simplex) {
        Int Q = simplex[0]->Q, G = simplex[0]->G;
        for (const Vertex* v : simplex) {
            Q = std::min(Q, v->Q);
            G = std::min(G, v->G);
        }

        Int productError = 0, previousWidths = 0, firstError = 0, tailError = 0;
        for (int i = 0; i < n; ++i) {
            const auto p = range(simplex, [i](const Vertex& v) { return v.p[i]; });
            const auto x = range(simplex, [i](const Vertex& v) { return v.x[i]; });
            productError += divide(Wide(previousWidths) * p.width(), 4 * S, true);
            previousWidths += p.width();
            // Twice the maximum gap of the square root above its chord.
            // The upper endpoint is at least one interval unit, even at 0.
            const Int error = divide(Wide(x.width()) * x.width(), 2 * (x.lo + x.hi), true);
            if (i == 0) firstError = error;
            else tailError += error;
        }
        const auto alpha = range(simplex, [](const Vertex& v) { return v.alpha; });
        const auto m = range(simplex, [](const Vertex& v) { return v.m; });
        const Int penalty = productError + firstError + up(S - sqrt2.lo / 2, tailError)
                          + divide(Wide(sqrt2.hi) * up(alpha.width(), m.width()), 4 * S, true);
        if (Q >= penalty) {
            ++spectral;
            return true;
        }

        G -= up(factor, firstError + tailError);
        if (G < 0) return false;
        for (int j = 0; j < pairs; ++j) {
            const auto f = range(simplex, [j](const Vertex& v) { return v.f[j]; });
            const auto h = range(simplex, [j](const Vertex& v) { return v.h[j]; });
            G -= divide(Wide(f.width()) * h.width(), 2 * S, true);
            if (G < 0) return false;
        }
        ++quadratic;
        return true;
    }

    void visit(Simplex simplex, int level = 0) {
        ++nodes;
        depth = std::max(depth, level);
        if (covered(simplex)) return;
        if (level >= maxDepth) throw std::runtime_error("unresolved simplex");

        // Any edge works. Use a deterministic score to match the reference traversal.
        int first = 0, second = 1;
        Int best = -1;
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < i; ++j) {
                Int score = 0;
                for (int k = 0; k < n; ++k) {
                    const Int a = simplex[i]->x[k].lo, b = simplex[j]->x[k].lo;
                    score += (a - b) * (a - b) / (S / 10 + a + b);
                }
                if (score > best) {
                    best = score;
                    first = i;
                    second = j;
                }
            }
        }

        Point midpoint{};
        for (int i = 0; i < n; ++i) {
            const Int sum = simplex[first]->exact[i] + simplex[second]->exact[i];
            if (sum % 2 != 0) throw std::runtime_error("inexact midpoint");
            midpoint[i] = sum / 2;
        }
        const Vertex middle(midpoint);
        Simplex left = simplex, right = simplex;
        left[first] = &middle;
        right[second] = &middle;
        visit(left, level + 1);
        visit(right, level + 1);
    }
};
}  // namespace

int main(int argc, char** argv) {
    const bool inputs = argc == 2 && std::string_view(argv[1]) == "--inputs";
    if (!inputs && argc != 1) throw std::runtime_error("expected no arguments or --inputs");
    if (inputs) std::cout << "simplices " << n - 1 << " dimension " << n << " grid " << grid
                          << " D " << D << " S " << S << " factor " << factor << '\n';
    Search search;
    for (int k = 1; k < n; ++k) {
        // Piece k has vertices u_1,...,u_k,v_k,...,v_6.
        std::array<Point, n> corners{};
        for (int i = 1; i <= k; ++i)
            for (int j = 0; j <= i; ++j) corners[i - 1][j] = D / (i + 1);
        for (int i = k; i < n; ++i) {
            corners[i][0] = 5 * D / 6;
            for (int j = 1; j <= i; ++j) corners[i][j] = D / (6 * i);
        }
        const std::array<Vertex, n> vertices{Vertex(corners[0]), Vertex(corners[1]),
            Vertex(corners[2]), Vertex(corners[3]), Vertex(corners[4]),
            Vertex(corners[5]), Vertex(corners[6])};
        Simplex simplex{};
        for (int i = 0; i < n; ++i) simplex[i] = &vertices[i];
        if (inputs) {
            std::cout << "piece " << k << '\n';
            for (const Vertex* v : simplex) {
                for (int j = 0; j < n; ++j) {
                    const Wide scaled = Wide(v->exact[j]) * grid;
                    if (scaled % D) throw std::runtime_error("inexact initial vertex");
                    if (j) std::cout << ' ';
                    std::cout << static_cast<Int>(scaled / D);
                }
                std::cout << '\n';
            }
            continue;
        }
        search.visit(simplex);
        if (search.nodes + k != 2 * (search.spectral + search.quadratic))
            throw std::runtime_error("inconsistent traversal counts");
        std::cout << "piece " << k << ": cumulative " << search.nodes << " nodes, depth "
                  << search.depth << ", spectral " << search.spectral << ", quadratic "
                  << search.quadratic << std::endl;
    }
    if (!inputs) std::cout << "All seven-dimensional simplex checks passed.\n";
}
