#include "../common/search.hpp"
P pts[] = {{100, 100, 500}, {0, -500, 0}, {-500, 0, 0}, {-500, 0, -500}, {0, -500, -500}};
constexpr int n = sizeof(pts) / sizeof(P);

static_assert(n <= 64);

struct Problem : Search {
  static constexpr int start = 12, limit = 61;
  N d;

  bool rec(Box b) {
    nt++;
    I x = 0, y = 0, z = 0;
    for (int i = 0; i < 3; i++) {
      I v = 5000000LL - I(b.l[i], b.h[i]);
      x = x + X[i] * v;
      y = y + Y[i] * v;
      z = z + Z[i] * v;
    }
    if (x.l > d || x.h < -1300000 || y.h < -1300000 || y.l > H || mag(z).l > H)
      return false;
    x.l = max(x.l, -1300000LL);
    x.h = min(x.h, d);
    y.l = max(y.l, -1300000LL);
    y.h = min(y.h, H);
    z.l = max(z.l, -H);
    z.h = min(z.h, H);
    auto allowed = [&](int k, int i, I q, bool high) {
      I world = q - X[i] * x - Y[i] * y - Z[i] * z;
      if (!k) {
        if (high && !(min(X[i].h, Y[i].h) > Z[i].l && Z[i].h > 0))
          return false;
        if (!high && !(max(X[i].l, Y[i].l) < Z[i].h && Z[i].l < 0))
          return false;
      }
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
      I a = X[i] * 1000000LL + Z[i] * 6000000LL;
      I b = Y[i] * 1000000LL + Z[i] * 6000000LL;
      I w = X[i] * 1000000LL + Y[i] * 1000000LL - Z[i] * 5000000LL;
      init.l[i] = max({0LL, -w.h, -a.h, -b.h});
      init.h[i] = min({K, K - w.l, K - a.l, K - b.l});
      if (init.l[i] > init.h[i])
        return false;
    }
    prepare(pts, n);
    return rec(init);
  }
};

int main() {
  check_signs<Problem>();
  printf("fork: passed %lld boxes, %lld assignments, depth %d\n", nodes, nt, dep);
}
