// Three implications about points .20 along the edges of a square face.
#include "../common/search.hpp"
constexpr P test1[] = {
    {0, 500, 200},    {0, -500, 0},     {0, 0, 500},       {0, 0, -500},    {0, -500, 200},
    {0, -500, -200},  {100, 600, 500},  {100, 600, -500},  {-500, 0, -500}, {-500, 500, 0},
    {0, 500, 500},    {0, 200, 500},    {0, -200, 500},    {0, 500, -500},  {50, 100, 500},
    {50, 200, 500},   {50, 150, 500},   {50, 50, 500},     {100, 100, 500}, {100, 150, 500},
    {100, -100, 500}, {100, -140, 500}, {100, -150, 500},  {50, -150, 500}, {50, -100, 500},
    {100, -500, 200}, {100, -500, 0},   {100, -500, -200}, {100, 0, 500},   {100, 200, 500},
    {100, -200, 500}, {275, 500, 500},  {275, 500, -500},  {100, 500, 500}, {100, 500, -500},
    {-500, -500, 0},  {-500, 0, 500},   {0, -600, 200},    {0, -600, 0},    {0, -600, -200},
    {0, 200, 600},    {0, 0, 600},      {0, -200, 600}};
constexpr P test2[] = {{0, 500, 200},   {0, -500, 0},     {0, 0, 500},    {0, 0, -500},
                       {100, 600, 500}, {100, 600, -500}, {-500, 500, 0}, {-500, 0, -500},
                       {0, -500, 200},  {0, -200, -500},  {0, 200, -500}};
constexpr P test3[] = {
    {0, 500, 200},  {0, -500, 0},    {0, 0, 500},      {0, 0, -500},     {0, 200, -500},
    {0, -500, 200}, {0, -500, -200}, {100, 600, 500},  {100, 600, -500}, {-500, 0, -500},
    {-500, 500, 0}, {0, 500, 500},   {100, -500, 0},   {100, -500, 200}, {100, -500, -200},
    {0, 500, 250},  {50, 500, 255},  {0, 500, 300},    {100, 500, 310},  {0, -600, 0},
    {0, -600, 200}, {0, -600, -200}, {0, 500, 400},    {0, 500, -500},   {-500, -500, 0},
    {-500, 0, 500}, {100, 500, 500}, {100, 500, -500}, {275, 500, 500},  {275, 500, -500}};
int n;
const P *pts;

struct Problem : Search {
  static constexpr int start = 12, limit = 90;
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
    if (x.l > d || x.h < 0 || y.h < -2500000LL || y.l > 4600000LL || mag(z).l > 2160000LL)
      return false;

    y.l = max(y.l, -2500000LL);
    y.h = min(y.h, 4600000LL);
    z.l = max(z.l, -2160000LL);
    z.h = min(z.h, 2160000LL);
    if (!projected(b, pts, y, z))
      return false;

    if (mag(x).h * mag(x).h + mag(y).h * mag(y).h < 2070000LL * 2070000LL)
      return false;
    if (mag(y).h * mag(y).h + (5000000LL - mag(z).l) * (5000000LL - mag(z).l) <
        3930000LL * 3930000LL)
      return false;
    auto allowed = [&](int, int i, I q, bool high) { return !high || (q - H * Y[i]).h > 0; };
    return branch(b, n, allowed, [&](Box t) { return rec(t); });
  }

  bool possible(I a, I b, I g, int sx, int sy, int e) {
    if (!orient(a, b, g, sx, sy, e))
      return false;
    d = min(5000000LL, (K - 5000000LL * (mag(X[0]) + mag(X[1]) + mag(X[2]))).h);
    Box init{};
    for (int i = 0; i < 3; i++)
      init.h[i] = K - Y[i].l / 2;
    prepare(pts, n);
    return rec(init);
  }
};

template <int Np> void check(int pass, const P (&points)[Np]) {
  static_assert(Np <= 64);
  pts = points;
  n = Np;
  nodes = nt = dep = 0;
  check_signs<Problem>();
  printf("relay %d: passed %d points, %lld boxes, %lld assignments, depth %d\n", pass, n, nodes, nt,
         dep);
}

int main() {
  check(1, test1);
  check(2, test2);
  check(3, test3);
}
