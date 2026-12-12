// Exact geometric checks for tiles with one edge midpoint and two face centres.
#include "../common/search.hpp"
P pts[] = {{-500, 0, 0},        {-500, -1000, 0},  {-500, -500, 500}, {0, -500, 500},
           {-500, 0, 500},      {100, 100, 500},   {100, 100, -500},  {0, -500, -500},
           {-500, 0, -500},     {0, -1000, 0},     {-1000, 0, 0},     {-1000, -500, 500},
           {-1000, -500, -500}, {-1000, -1000, 0}, {-1000, -500, 0},  {0, -300, -500},
           {100, -300, -500},   {100, -700, -500}, {100, -500, -500}, {-250, -500, 500}};
constexpr int nmax = sizeof(pts) / sizeof(P);
int n;

static_assert(nmax <= 64);
int mode;

struct Problem : Search {
  static constexpr int start = 8, limit = 48;

  bool rec(Box b) {
    nt++;
    auto allowed = [&](int, int, I, bool) { return true; };
    return branch(b, n, allowed, [&](Box t) { return rec(t); });
  }

  bool possible(I a, I b, I g, int sx, int sy, int e) {
    if (!orient(a, b, g, sx, sy, e))
      return false;
    Box init{};
    for (int i = 0; i < 3; i++) {
      I w = -H * Y[i], f = mode ? -H * X[i] - K * Y[i] : -H * X[i] - H * Y[i] - H * Z[i];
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
  for (mode = 0; mode < 2; mode++) {
    n = mode ? nmax : 16;
    if (mode)
      pts[1] = P(-500, -500, -500);
    check_signs<Problem>();
    printf("eff mode %d: cumulative %lld boxes, %lld assignments, depth %d\n", mode, nodes, nt,
           dep);
    fflush(stdout);
  }
  printf("eff: passed %lld boxes, %lld assignments, depth %d\n", nodes, nt, dep);
}
