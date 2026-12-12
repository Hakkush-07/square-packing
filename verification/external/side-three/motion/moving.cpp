// Exhaustive proof of the moving-point lemma for Z[1] >= 1/20.
// All intervals are closed. No floating point operations.
#include "../common/vertical.hpp"
const I base(80 * per), rate(200 * per);

// An interval for h, with exact rational endpoints.
struct Frac {
  N n, d;

  bool operator<(Frac b) const { return Wide(n) * b.d < Wide(b.n) * d; }
};

struct Range {
  Frac lo, hi;

  bool valid() const { return !(hi < lo); }

  void include(Range b) {
    lo = min(lo, b.lo);
    hi = max(hi, b.hi);
  }

  // Retain the relaxed inequality constant + slope*h >= 0.
  bool cut(I constant, I slope) {
    N c = constant.h, m = slope.h;
    if (m > 0)
      lo = max(lo, Frac{-c, m});
    if (m < 0)
      hi = min(hi, Frac{c, -m});
    if (!m && c < 0)
      return false;
    return valid();
  }
};

const Range emptyRange{{1, 1}, {0, 1}}, fullRange{{0, 1}, {1, 10}};

struct Orientation : VerticalFrame {
  using VerticalFrame::VerticalFrame;

  // i,k are upper faces violated by the first and second points.
  bool possible(int i, int k, I u, I v) const {
    I a = X[i] + rate * Y[i], b = Z[k] + rate * X[k];
    I px((u.l < 0 ? 170 : 275) * per), py((v.l < 0 ? 170 : 275) * per);
    I ci[3], ck[3];
    for (int j = 0; j < 3; j++) {
      ci[j] = common(i, j, u, v) + base * Y[i] * Z[j];
      ck[j] = common(k, j, u, v) + base * X[k] * Z[j];
    }
    Range h = fullRange;
    auto bottom = [&](I p, I q) {
      Range joint = emptyRange;
      for (int j = 0; j < 3; j++) {
        if (Z[j].h < 19 * per)
          continue;
        I G = p * X[j] + q * Y[j];
        Range r = h;
        if (i == j) {
          if (!r.cut(Z[i] - one - p * X[i] + (base - q) * Y[i], a))
            continue;
        } else if (!r.cut(ci[j] - Z[i] * G, a * Z[j]))
          continue;
        if (k == j) {
          if (!r.cut(Z[k] - one + (base - p) * X[k] - q * Y[k], b))
            continue;
        } else if (!r.cut(ck[j] - Z[k] * G, b * Z[j]))
          continue;
        // Extra necessary condition from a projected parallelogram.
        auto projection = [&](bool first, int f, const I *L, const I *H) {
          if (L[f].h >= -940 * per)
            return true;
          Range hull = emptyRange;
          for (int m = 0; m < 3; m++)
            if (m != f)
              for (int e : {-1, 1}) {
                I P = signmul(e, Z[m]), Q = signmul(-e, H[m]);
                if (Q.h <= 0)
                  continue;
                I T = Z[j] * (half * L[f] + half * Q + base * P) + Q * (half * Z[j] - half - G) +
                      (Q * X[j] - (first ? zero : Z[j] * P)) * u +
                      (Q * Y[j] - (first ? Z[j] * P : zero)) * v;
                I M = Z[j] * (rate * P + (first ? zero : Q));
                Range alt = r;
                if (alt.cut(T, M))
                  hull.include(alt);
              }
          r = hull;
          return r.valid();
        };
        if (!projection(true, i, X, Y) || !projection(false, k, Y, X))
          continue;
        joint.include(r);
      }
      h = joint;
      return h.valid();
    };
    I t(20 * per), m(100 * per);
    return bottom(px, py) && bottom(m, m) && bottom(t, t) && bottom(px, t) && bottom(t, py);
  }

  bool ruled_out() const {
    if (Z[1].l > Z[0].h || Z[1].h < 50 * per)
      return true;
    for (int i = 0; i < 3; i++) {
      if ((X[i] + rate * Y[i]).l >= 0)
        continue; // first point ends at W
      for (int k = 0; k < 3; k++)
        for (int o = 0; o < 4; o++) {
          I u = o & 1 ? I(-100 * per, 0) : I(0, min(S / 2, D[0].h));
          I v = o & 2 ? I(-100 * per, 0) : I(0, min(S / 2, D[1].h));
          if (possible(i, k, u, v))
            return false;
        }
    }
    return true;
  }
};

int main() { Subdivision<Orientation>{}.run("moving"); }
