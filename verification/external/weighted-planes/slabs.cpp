// Exact finite covers for SquarePacking.CubePacking.GridPlanes.Covered.
// Input comes from Export.lean. Each visit either closes a rational leaf or
// checks both children obtained by splitting the original closed box.

#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using Int = std::int64_t;
constexpr Int S = 100'000'000;  // lengths and probabilities
constexpr Int T = 10'000;       // weights
constexpr Int square(Int x) { return x * x; }

constexpr Int floorRoot(Int x) {
    Int lo = 0, hi = S + 1;
    while (lo + 1 < hi) {
        const Int mid = (lo + hi) / 2;
        if (square(mid) <= x) lo = mid;
        else hi = mid;
    }
    return lo;
}

// floor(S * UniformCap.formula [b/S, c/S] 0 (d/S)), for b >= c >= 0.
// Expand the two finite differences of the truncated square. The last term
// vanishes when 0 < d < b+c. A zero width removes one difference.
constexpr Int capFloor(Int d, Int b, Int c) {
    if (d <= 0) return 0;
    if (d >= b + c) return S;
    if (c == 0) return S * d / b;
    const Int numerator = square(d) - square(std::max<Int>(0, d - b))
                                   - square(std::max<Int>(0, d - c));
    return static_cast<Int>(static_cast<__int128>(S) * numerator / (2 * b * c));
}

static_assert(floorRoot(square(S) - 1) == S - 1 && floorRoot(square(S)) == S);
static_assert(capFloor(0, 0, 0) == 0 && capFloor(1, 0, 0) == S);
static_assert(capFloor(1, 3, 0) == S / 3 && capFloor(3, 3, 0) == S);
static_assert(capFloor(S, S, S) == S / 2 && capFloor(2 * S, S, S) == S);
static_assert(capFloor(1, 3, 2) == S / 12 && capFloor(2, 3, 2) == S / 3);
static_assert(capFloor(3, 3, 2) == 2 * S / 3 && capFloor(4, 3, 2) == 11 * S / 12);

struct Box {
    std::array<Int, 3> lo, hi;  // b, c, h
};

struct Plane {
    Int z, weight;
};

struct Search {
    Int k;
    std::vector<Plane> planes;
    Int leaves = 0, paid = 0;
    int maxDepth = 0;

    void visit(const Box& box, int depth) {
        maxDepth = std::max(maxDepth, depth);
        // Box.tighten and Box.excluded
        const auto [b0, c, h] = box.lo;
        const auto [u, v0, w] = box.hi;
        const Int b = std::max(b0, c), v = std::min(v0, u);
        if (b > u || c > v || 2 * square(b) + square(c) > square(S)) {
            ++leaves;
            return;
        }

        // Check the square inequalities of Box.accepts on the actual witnesses.
        const Int a = std::max(b, floorRoot(std::max<Int>(0, square(S) - square(u) - square(v))));
        const Int A = std::min(S, floorRoot(square(S) - square(b) - square(c)) + 1);
        if ((a > b && square(a) + square(u) + square(v) > square(S)) ||
            square(A) + square(b) + square(c) < square(S))
            throw std::runtime_error("invalid bounds for the largest component");
        if (a > A || 2 * h + a + b + c > k * S) {
            ++leaves;
            return;
        }

        // Lower bound on S times the rational weighted band sum.
        Int mass = 0;
        for (const auto& [z, weight] : planes) {
            const Int lower = capFloor(z - w, u, v);
            const Int d = z - h - a;
            const Int upper = d <= 0 ? 0 : std::min(S, capFloor(d, b, c) + 1);
            mass += weight * std::max<Int>(0, lower - upper);
        }
        if (mass >= T * A) {
            ++leaves;
            ++paid;
            return;
        }

        // Covered.splitB / splitC / splitH. Keep the cut in both children.
        int axis = 0;
        for (int j = 1; j < 3; ++j)
            if (box.hi[j] - box.lo[j] > box.hi[axis] - box.lo[axis]) axis = j;
        const Int mid = (box.lo[axis] + box.hi[axis]) / 2;
        if (mid <= box.lo[axis] || depth >= 84) {
            std::cerr << "side " << k << ", unresolved box at depth " << depth
                      << " with lower corner " << b0 << ' ' << c << ' ' << h << '\n';
            throw std::runtime_error("subdivision limit reached");
        }
        Box left = box, right = box;
        left.hi[axis] = right.lo[axis] = mid;
        visit(left, depth + 1);
        visit(right, depth + 1);
    }
};

// Reproduce the original phase statistic as a cross-check. The proof for
// b <= 1/1000 is already in Lean and does not use this computation.
Int phaseMinimum(Int k, const std::vector<Int>& weights) {
    Int minimum = 100 * T;
    for (Int j = 0; j <= (k - 1) * 500; ++j) {
        Int sum = 0;
        for (Int r = 0; r < 100; ++r) {
            Int w = T;
            for (Int p = r; p <= 100 * k; p += 100)
                if (j < 10 * p && 10 * p < j + 1003) w = std::min(w, weights[p]);
            sum += w;
        }
        minimum = std::min(minimum, sum);
    }
    return minimum;
}

void checkSide(Int k) {
    Int side, firstCount, count;
    Box root;
    if (!(std::cin >> side >> firstCount >> root.lo[0] >> root.hi[0]
                   >> root.lo[1] >> root.hi[1] >> root.lo[2] >> root.hi[2] >> count)
        || side != k || count < 1 || count > 100 * k + 1)
        throw std::runtime_error("invalid or missing side header");
    // Bounds on the parsed input ensure the integer operations above fit.
    for (int j = 0; j < 3; ++j)
        if (root.lo[j] < 0 || root.lo[j] > root.hi[j] || root.hi[j] > (j == 2 ? k * S : S))
            throw std::runtime_error("invalid root box");

    Search search{k, {}};
    std::vector<Int> weights(100 * k + 1);
    Int sum = 0, previous = -1;
    for (Int i = 0; i < count; ++i) {
        Int p, weight;
        if (!(std::cin >> p >> weight) || p <= previous || p > 100 * k ||
            weight <= 0 || weight > T)
            throw std::runtime_error("invalid plane table");
        previous = p;
        weights[p] = weight;
        search.planes.push_back({p * (S / 100), weight});
        sum += weight;
    }
    const Int cost = k * k * sum;
    const Int phase = phaseMinimum(k, weights);
    if (firstCount != cost / T + 1 || 998 * phase < 1000 * T)
        throw std::runtime_error("failed budget or phase check");
    std::cout << "side " << k << ", cost " << cost << "/10000, minimum phase sum "
              << phase << "/10000\n";
    search.visit(root, 0);
    std::cout << "passed " << search.leaves << " leaves, " << search.paid
              << " by area, max depth " << search.maxDepth << std::endl;
}
}  // namespace

int main() {
    try {
        for (Int k = 4; k <= 8; ++k) checkSide(k);
        std::cin >> std::ws;
        if (!std::cin.eof()) throw std::runtime_error("unexpected trailing input");
    } catch (const std::exception& e) {
        std::cerr << "weighted planes: " << e.what() << '\n';
        return 1;
    }
}
