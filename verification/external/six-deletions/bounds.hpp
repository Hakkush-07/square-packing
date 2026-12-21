// Contracts for the affine-rail checks in rules.py. Validate the numbers
// actually used in the subdivision, with no square roots or divisions here.
// Coordinates use G. A slope tick is 1/D, with D supplied by each replay.
#pragma once
#include <cassert>
#include <algorithm>

namespace bounds {
using Int = long long;
using Wide = __int128;
constexpr Int G = 1000000000LL, H = G / 2;

inline void level(Int D, Int t, Int s, Int w, Int span) {
    assert(0 <= t && t <= D && G <= s && s < 2 * G);
    Wide exact = Wide(G) * G * (D * D + t * t);
    assert(Wide(s) * s * D * D <= exact && exact < Wide(s + 1) * (s + 1) * D * D);
    assert(w >= 0 && Wide(2) * w * D * (G + s + 1) <= Wide(G) * G * t);
    assert(Wide(2) * span * D * (s + 1) <= Wide(G) * G * (D + t));
}

// Starting at the lower wall, a cut may increase the slope of a rail
// with intercept H. Bound the subtracted slope tick before dividing.
inline void wall(Int D, Int t, Int upper, Int cut) {
    assert(0 < t && 16 * t <= D && cut <= H);
    assert(Wide(2) * cut * upper * (G + upper) * D <=
           Wide(G) * G * (Wide(G + upper) * D - Wide(G) * t));
}

// d = signed line height minus base, v = signed normal velocity.
// The returned endpoint must satisfy BOTH interpolants. The second
// inequality uses the tangent for nonnegative z and the secant otherwise.
inline void reach(Int D, Int a, Int b, Int t, Int s, Int w, Int d, Int v, Int result) {
    assert(0 <= a && a < b && b <= D && (t == a || t == b));
    Wide debit = Wide(std::max<Int>(0, v + G / 4)) * (b - a) * (b - a);
    assert(Wide(4) * result * D * D + debit <=
           Wide(2) * s * D * D - Wide(4) * d * t * D + Wide(4) * v * t * t);
    Int z = H + d, residual = result - w + v;
    if (z < 0) {
        assert(a > 0 && Wide(residual) * t <= Wide(z) * D);
    } else {
        Int m = a ? a + b : 2 * b;
        assert(t <= m && Wide(residual) * m * m <= Wide(4) * z * D * (m - t));
    }
}

inline void marginal(Int D, Int t, Int delta, Int s, Int q, Int v, Int hi, Int result) {
    Wide y = Wide(q) * D + Wide(v) * t;
    assert(y <= Wide(hi) * D);
    Wide d = y - Wide(58 * (G / 10)) * D;
    Int K = std::max<Int>(0, hi - 58 * (G / 10)) + 2 * (v >= 0 ? v : -v);
    assert(Wide(8) * (result - H) * G * D * D + Wide(K) * G * delta * delta
           <= 8 * d * (s + (d < 0)) * D);
}
} // namespace bounds
