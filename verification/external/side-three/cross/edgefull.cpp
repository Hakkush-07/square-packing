// Exhaustive proof of the cross-edge constraint for Z[1] >= 1/20.
// All intervals are closed. No floating point operations.
#include "../common/vertical.hpp"

struct Orientation : VerticalFrame {
  using VerticalFrame::VerticalFrame;

  // i is the column violated by the single upper point.

  bool possible(int i, I u, I v) const {
    I px((u.l < 0 ? 170 : 275) * per), py((v.l < 0 ? 170 : 275) * per);
    I ci[3];
    for (int j = 0; j < 3; j++)
      ci[j] = common(i, j, u, v) + I(20 * per) * Z[j] * Y[i];
    auto bottom = [&](I p, I q) {
      for (int j = 0; j < 3; j++) {
        if (Z[j].h < min({p.l, q.l, 19 * per}) / 2)
          continue;
        I G = p * X[j] + q * Y[j];
        if (i == j) {
          if ((Z[i] - one - G + I(20 * per) * Y[i]).h <= 0)
            continue;
        } else if ((ci[j] - Z[i] * G).h <= 0)
          continue;

        auto project = [&](bool axis, const I *L, const I *H) {
          if (L[i].h >= -940 * per)
            return true;
          for (int m = 0; m < 3; m++)
            if (m != i)
              for (int e : {-1, 1}) {
                I P = signmul(e, Z[m]), Q = signmul(-e, H[m]);
                if (Q.h <= 0)
                  continue;
                I T = Z[j] * (half * L[i] + half * Q + (axis ? I(20 * per) * P : zero)) +
                      Q * (half * Z[j] - half - G) + (Q * X[j] - (axis ? zero : Z[j] * P)) * u +
                      (Q * Y[j] - (axis ? Z[j] * P : zero)) * v;
                if (T.h > 0)
                  return true;
              }
          return false;
        };
        if (!project(true, X, Y) || !project(false, Y, X))
          continue;
        return true;
      }
      return false;
    };
    I t(20 * per), m(100 * per);
    if (u.l > 0 && !bottom(I(505 * per), I(20 * per)))
      return false;
    if (!(bottom(px, py) && bottom(m, m) && bottom(t, t) && bottom(px, t) && bottom(t, py)))
      return false;
    for (N a : {1, 2, 5, 10, 20, 50, 100, 150}) {
      I d(per * a);
      if (!bottom(d, d))
        return false;
      if (u.l > 0) {
        I h((528 * per - d.l * 93 / 100));
        if (!bottom(h, d))
          return false;
      }
    }
    return true;
  }

  bool ruled_out() const {
    if (Z[1].l > Z[0].h || Z[1].h < 50 * per)
      return true;
    for (int i = 0; i < 3; i++) {
      // Upper violation is incompatible with the contained shifted point unless this slope is
      // negative.
      if ((X[i] + I(800 * per) * Y[i]).l >= 0)
        continue;
      for (int o = 0; o < 9; o++) {
        auto span = [](int i, N d) {
          return i == 0   ? I(-100 * per, 0)
                 : i == 1 ? I(0, min(d, 250 * per))
                          : I(250 * per, min(S / 2, d));
        };
        I u = span(o % 3, D[0].h);
        I v = span(o / 3, D[1].h);
        if (u.l > u.h || v.l > v.h)
          continue;
        if (possible(i, u, v))
          return false;
      }
    }
    return true;
  }
};

int main() { Subdivision<Orientation>{}.run("crossedge"); }
