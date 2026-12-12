#include "../common/dyadic.hpp"

bool test(I t, I u, I v) {
  I A = cs(t), B = sn(t), s = sn(u), c = cs(u), X = cs(v), Y = sn(v);
  I x[3] = {s * A, -A * c * X - B * Y, -A * c * Y + B * X};
  I y[3] = {s * B, -B * c * X + A * Y, -B * c * Y - A * X};
  I z[3] = {c, s * X, s * Y};
  I w = y[0] + ab(y[1]) + ab(y[2]);
  w.l = max(S, w.l);
  I d = 2 - w;

  I wx = x[0] + ab(x[1]) + ab(x[2]);
  I D = 100 * (X + Y - A * d) - 160 * s * X * Y;
  // D is 100 times X+Y-A*d-1.6*s*X*Y.  Here d=2*dy.
  // For |h|<=dx the earlier chord theorem applies.
  if (wx.h * 100 <= 154 * S)
    return true;
  if (D.l >= 46 * B.h)
    return true;
  if ((wx.h * 100 > 160 * S) && D.l < 40 * B.h)
    return false;

  // Remaining case requires centre x<.4. Exclude it via F and adjacent E.
  I p = s * A, q = s * B;
  if ((4 * p + 5 * d * q).h > 5 * S)
    return false;
  for (int i = 1; i < 3; i++) {
    I a = ab(x[i]), b = ab(y[i]), m = z[(i + 1) % 3], n = z[(i + 2) % 3];
    if ((4 * a + 5 * d * b).h > 5 * S)
      return false;
    if ((4 * b + 5 * d * a).h > 5 * (m + n - m * n).l)
      return false;
  }
  return true;
}

long long nn = 0;
int maxdepth = 0;

void check(I t, I u, I v, int dep = 0) {
  nn++;
  maxdepth = max(maxdepth, dep);
  if (test(t, u, v))
    return;
  if (dep >= 72) {
    printf("BAD %lld %lld %lld\n", t.l, u.l, v.l);
    fflush(stdout);
    exit(1);
  }
  I p[3] = {t, u, v};
  int j = dep % 3;
  I orig = p[j];
  LL m = (orig.l + orig.h) / 2;
  p[j].h = m;
  check(p[0], p[1], p[2], dep + 1);
  p[j] = I(m, orig.h);
  check(p[0], p[1], p[2], dep + 1);
}

int main() {
  check({0, S}, {0, S}, {0, S});
  printf("shield: passed %lld nodes depth %d\n", nn, maxdepth);
}
