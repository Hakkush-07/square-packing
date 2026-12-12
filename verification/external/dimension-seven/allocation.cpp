// Six-coordinate allocation test. See arithmetic.md and Hosono-MIT-LICENSE
// for the mathematical argument and attribution to H. Hosono (wand125).

#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string_view>

namespace {
using Int = std::int64_t;
using Wide = __int128;
constexpr Int N = 32'768;
constexpr Int scale = 10000, limit = 10077, terms = 5, maxK = scale * N;
constexpr std::array<Int, 5> c{7071, 2940, -625, 550, -300};
constexpr Wide N2 = Wide(N) * N, N3 = N2 * N, N4 = N3 * N, N5 = N4 * N;

// 10000 N^4 r(d/N), with signed d between -N and N.
constexpr Wide polynomial(Wide d) {
    return c[0] * N4 + d * (c[1] * N3 + d * (c[2] * N2 + d * (c[3] * N + c[4] * d)));
}

// 10000 N^3 r'(d/N). Only the choice of a candidate depends on this.
constexpr Wide derivative(Wide d) {
    return c[1] * N3 + d * (2 * c[2] * N2 + d * (3 * c[3] * N + 4 * c[4] * d));
}

static_assert(polynomial(-N) == 2656 * N4 && polynomial(N) == 9636 * N4);
static_assert(2 * N - 1 >= terms);  // y = 1 is feasible even at x = N-1.

// Propose B = k/10000 by tangency near y/N = sqrt((1-(x/N)^2)/5).
// The same nonnegative k must pass every interval in the y traversal.
Wide candidate(Int x) {
    Int y = 1, high = N;
    while (y + 1 < high) {
        const Int mid = (y + high) / 2;
        if (terms * mid * mid <= N2 - x * x) y = mid;
        else high = mid;
    }
    const Wide k = (scale * N4 - polynomial(x - y) + y * derivative(x - y)) / (2 * y * N3);
    if (k < 0 || k > maxK) throw std::runtime_error("slope outside arithmetic bounds");
    return k;
}

// X in [x,x+1]/N, Y in [low,high]/N. Multiply the upper bound by 10000 N^5.
Int check(Int x, Wide k, Int low, Int high) {
    const Wide upper = (x + 1) * scale * N4 + k * (N2 - x * x) * N3
                     + terms * (high * (scale * N4 - polynomial(x - high)) - k * low * low * N3);
    if (upper <= limit * N5) return 1;

    const Int mid = (low + high) / 2;
    if (mid == low) {
        std::cerr << "Unresolved allocation interval at " << x << ", " << low << '\n';
        throw std::runtime_error("allocation check failed");
    }
    return check(x, k, low, mid) + check(x, k, mid, high);
}
}  // namespace

int main(int argc, char** argv) {
    if (argc == 2 && std::string_view(argv[1]) == "--inputs") {
        std::cout << "allocation N " << N << " scale " << scale << " maxK " << maxK
                  << " terms " << terms << " limit " << limit << "\ncoefficients";
        for (Int a : c) std::cout << ' ' << a;
        std::cout << '\n';
        return 0;
    }
    if (argc != 1) throw std::runtime_error("expected no arguments or --inputs");
    Int leaves = 0;
    for (Int x = 0; x < N; ++x) leaves += check(x, candidate(x), 0, N);
    std::cout << "Allocation passed " << leaves << " leaves\n";
}
