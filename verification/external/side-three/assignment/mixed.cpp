// Exact geometric checks for the mixed face and edge lemma.
#include "../common/search.hpp"
P pts[] = {
    {0, -500, 500},     {0, -500, -500},     {-500, 0, 500},     {-500, 0, -500},
    {0, -500, 0},       {-500, 0, 0},        {0, -1000, 0},      {-1000, 0, 0},
    {-500, -1000, 500}, {-500, -1000, -500}, {-1000, -500, 500}, {-1000, -500, -500},
    {-1000, -1000, 0},  {0, 100, 600},       {0, 100, 186},      {0, 0, -500},
    {100, 0, -500},     {0, 100, -500},      {275, 275, -500},   {100, 100, -500},
};
constexpr int nmax = sizeof(pts) / sizeof(P);
int n;

static_assert(nmax <= 64);
int mode, test, miss;

struct Problem : Search {
  static constexpr int start = 8, limit = 48;
  N d;

  bool rec(Box b) {
    nt++;
    I x, y, z;
    for (int pass = 0; pass < 2; pass++) {
      x = 0;
      y = 0;
      z = 0;
      for (int i = 0; i < 3; i++) {
        I v = 5000000LL - I(b.l[i], b.h[i]);
        x = x + X[i] * v;
        y = y + Y[i] * v;
        z = z + Z[i] * v;
      }
      if (x.l > d || x.h < -1000000LL || x.h < y.l || y.h < -2230000LL || y.l > 5000000LL ||
          mag(z).l > 5000000LL)
        return false;
      x.l = max(x.l, -1000000LL);
      x.h = min(x.h, d);
      y.l = max(y.l, -2230000LL);
      if (test >= 6 && y.l > -1000000LL)
        return false;
      y.h = min(y.h, (test >= 6 ? -1000000LL : 5000000LL));
      z.l = max(z.l, -5000000LL);
      z.h = min(z.h, 5000000LL);
      if ((test < 0 && y.l > -1000000LL) || x.h < y.l || mag(z).l > y.h + H)
        return false;
      if (x.l >= 0 && y.l >= 0 && mag(z).l > 3000000LL)
        return false;

      if (mode != 0) {
        if (mag(x + H).h * mag(x + H).h + mag(y + H).h * mag(y + H).h + mag(z).h * mag(z).h <
            (x.l + H) * K)
          return false;
        if (x.l >= 0) {
          if (mag(y + H).h * mag(y + H).h + mag(z).h * mag(z).h < 3930000LL * 3930000LL)
            return false;
          if (mag(y + H).h * mag(y + H).h + (H - mag(z).l) * (H - mag(z).l) < 3930000LL * 3930000LL)
            return false;
        }
      } else {
        if (mag(x).h * mag(x).h + mag(y + 3250000LL).h * mag(y + 3250000LL).h <
            2070000LL * 2070000LL)
          return false;
        if (mag(x - 1000000LL).h * mag(x - 1000000LL).h +
                mag(y + 3140000LL).h * mag(y + 3140000LL).h <
            2070000LL * 2070000LL)
          return false;
        if (x.l >= 0) {
          if (mag(y + 3250000LL).h * mag(y + 3250000LL).h + (H - mag(z).l) * (H - mag(z).l) <
              3930000LL * 3930000LL)
            return false;
          if (mag(y + 3140000LL).h * mag(y + 3140000LL).h + (H - mag(z).l) * (H - mag(z).l) <
              4370000LL * 4370000LL)
            return false;
        }
      }
      if (!narrow(b, x, y, z))
        return false;
    }
    if (!projected(b, pts, y, z))
      return false;

    auto allowed = [&](int, int i, I q, bool high) {
      I world = q - X[i] * x - Y[i] * y - Z[i] * z;
      return high ? world.h > H : world.l < -H;
    };
    return branch(b, n, allowed, [&](Box t) { return rec(t); });
  }

  bool possible(I a, I b, I g, int sx, int sy, int e) {
    if (!orient(a, b, g, sx, sy, e))
      return false;
    d = min(5000000LL, (K - 5000000LL * (mag(X[0]) + mag(X[1]) + mag(X[2]))).h);
    Box init{};
    for (int i = 0; i < 3; i++) {
      I w = X[i] * 1000000LL + Y[i] * 1000000LL + Z[i] * 5000000LL;
      I f = mode == 0   ? -H * Y[i]
            : mode == 1 ? -H * X[i]
                        : -H * Y[i] - H * X[i] + (mode == 3 ? -H : H) * Z[i];
      init.l[i] = max({0LL, -w.h, -f.h});
      init.h[i] = min({K, K - w.l, K - f.l});
      if (init.l[i] > init.h[i])
        return false;
    }
    prepare(pts, n);
    return rec(init);
  }
};

int main() {
  for (mode = 0; mode < 4; mode++) {
    for (test = -1; test < (mode == 0 ? 10 : 6); test++) {
      if (mode == 0 && test < 0)
        continue;
      for (miss = 0; miss < 2; miss++) {
        pts[4] = (mode == 0 ? P(0, -325, 500) : P(0, -500, 0));
        pts[5] = (mode == 0 ? P(0, -325, -500) : mode == 1 ? P(-500, -500, 500) : P(-500, 0, 0));
        pts[6] = (mode == 0 ? P(100, -314, 500) : P(0, -1000, 0));
        pts[7] = (mode == 0 ? P(100, -314, -500) : P(-1000, 0, 0));
        n = test >= 6 ? nmax : nmax - 5;
        pts[nmax - 7] = P(miss ? 100 : 0, miss ? 0 : 100, 600);
        pts[nmax - 6] = test < 0 ? pts[0]
                                 : P(test >= 4 ? 100 : 0, test >= 2 && test < 4 ? 100 : 0,
                                     (test % 2 ? 1 : -1) * 200);
        if (test >= 6)
          pts[nmax - 6] =
              P((test & 1) ? 0 : (test < 8 ? 80 : 20), (test & 1) ? (test < 8 ? 80 : 20) : 0, 500);
        check_signs<Problem>();
      }
    }
    printf("mixed mode %d: cumulative %lld boxes, %lld assignments, depth %d\n", mode, nodes, nt,
           dep);
    fflush(stdout);
  }
  printf("mixed: passed %lld boxes, %lld assignments, depth %d\n", nodes, nt, dep);
}
