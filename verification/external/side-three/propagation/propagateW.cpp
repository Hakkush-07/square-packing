// Exact geometric check for propagation when a corresponding shifted mark is present.
#include "../common/search.hpp"
P pts[] = {
    {0, 0, -200},       {0, -1000, -200},    {0, -300, 500},     {0, -700, 500},
    {0, -500, 500},     {0, -500, -500},     {-500, 0, 500},     {-500, 0, -500},
    {-500, -500, 500},  {-500, 0, 0},        {0, -1000, 0},      {-1000, 0, 0},
    {-500, -1000, 500}, {-500, -1000, -500}, {-1000, -500, 500}, {-1000, -500, -500},
    {-1000, -1000, 0},  {-500, -500, -500},  {100, 100, -500},   {0, 100, 600},
};
constexpr int n = sizeof(pts) / sizeof(P);

static_assert(n <= 64);

struct Problem : Search {
  static constexpr int start = 8, limit = 90;
  N d, d2, d3;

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
      x.l = max(x.l, -7661000LL);
      x.h = min(x.h, d);
      y.l = max(y.l, -7661000LL);
      y.h = min(y.h, d2);
      z.l = max(z.l, -3661000LL);
      z.h = min(z.h, d3);
      if (x.l > x.h || y.l > y.h || z.l > z.h)
        return false;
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
    d2 = min(3661000LL, (K - H * (mag(Y[0]) + mag(Y[1]) + mag(Y[2]))).h);
    d3 = min(8661000LL, (K + H - H * (mag(Z[0]) + mag(Z[1]) + mag(Z[2]))).h);
    Box init{};
    for (int i = 0; i < 3; i++) {
      I w = X[i] * 1000000LL + Y[i] * 1000000LL + Z[i] * 5000000LL;
      I f = -H * Y[i];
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
  for (int pass = 0; pass < 2; pass++) {
    if (pass)
      pts[n - 1] = P(100, 0, 600);
    check_signs<Problem>();
  }
  printf("propagateW: passed %lld boxes, %lld assignments, depth %d\n", nodes, nt, dep);
}
