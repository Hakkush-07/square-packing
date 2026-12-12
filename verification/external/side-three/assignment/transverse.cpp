#include "../common/dyadic.hpp"

bool test(I t, I u, I v, int f) {
  I A = cs(t), B = sn(t), s = sn(u), c = cs(u), X = cs(v), Y = sn(v);
  if (!f && B.h * 1000 <= S)
    return true;
  I x[3] = {s * A, -A * c * X - B * Y, -A * c * Y + B * X};
  I y[3] = {s * B, -B * c * X + A * Y, -B * c * Y - A * X};
  I z[3] = {c, s * X, s * Y};
  I w = y[0] + ab(y[1]) + ab(y[2]);
  w.l = max(S, w.l);
  I d = 2 - w;
  // f=1 possible centre missed due to first column at x=.4 and y=.5+d/2
  // f=0 possible short chord through (0,.5,*) due to first column
  if (d.h * 5 < 2 * S)
    return true;
  if (f) {
    if (y[0].l * 5 >= 4 * S)
      return true;
    if ((4 * x[0] + 5 * d * y[0]).h <= 5 * S)
      return true;
  } else {
    I D = X + Y - s * X * Y - A * d;
    // cancellation-free version
    I alt =
        (1 - A) * (1 - A) + (1 - s * X) * Y + A * s * B + A * B * c * Y + A * ab(B * c * X - A * Y);
    LL low = alt.l - (2 * Y.h * Y.h + S - 1) / S;
    D.l = max(D.l, low);
    if (D.l * 10 >= 8 * B.h)
      return true;
    if (D.l * 100 < 74 * B.h)
      return false;
  }
  // Chords at (.5,.6), (.6,.5), (.5,.5).
  // The actual v is in [.2,d/2]. Test all endpoints in x and v.
  for (int i = 0; i < 3; i++) {
    I a = z[(i + 1) % 3], b = z[(i + 2) % 3];
    if (d.h * 100 <= 88 * S && (a * a + b * b).h * 100 <= 16 * S)
      continue;
    I m = a + b - 2 * a * b;
    for (int k : {0, 1, 2})
      for (int j : {20 + 20 * (k == 1), 26 + 20 * (k == 1)}) {
        I p = j * y[i] + (f ? 100 : -100) * d * x[i] - (f ? 1 : -1) * (20 * (k == 0)) * x[i];
        I p2 = j * y[i] + (f ? 1 : -1) * (40 - 20 * (k == 0)) * x[i];
        if (ab(p).h > 100 * m.l || ab(p2).h > 100 * m.l) {
          if (f || k != 1)
            return false;
          for (int u = 0; u < 3; u++)
            for (int w = 0; w < 3; w++)
              if (u != w) {
                // Compare upper and lower ends at (.6,.5) and (0,.5) in both orders.
                I a = z[u], b = z[w];
                I T = (a + b - a * b) * 50;
                I W = b * x[u] - a * x[w], Y = b * y[u] - a * y[w];
                for (int l : {37, 40}) {
                  I offset = l * W + I(2 * S / 5, d.h) * (-50) * Y;
                  if ((T + offset - 60 * b * x[u]).l < 0 || (T + offset + 60 * a * x[w]).l < 0)
                    return false;
                }
              }
          break;
        }
      }
  }
  return true;
}

long long nn[2] = {};
int maxdepth[2] = {};

void check(I t, I u, I v, int f, int dep = 0) {
  nn[f]++;
  maxdepth[f] = max(maxdepth[f], dep);
  if (test(t, u, v, f))
    return;
  if (dep >= 72) {
    printf("BAD %d %lld %lld %lld %.7f %.7f %.7f\n", f, t.l, u.l, v.l, double(t.l) / S,
           double(u.l) / S, double(v.l) / S);
    fflush(stdout);
    exit(1);
  }
  I p[3] = {t, u, v};
  int j = dep % 3;
  I orig = p[j];
  LL m = (orig.l + orig.h) / 2;
  p[j].h = m;
  check(p[0], p[1], p[2], f, dep + 1);
  p[j] = I(m, orig.h);
  check(p[0], p[1], p[2], f, dep + 1);
}

int main() {
  for (int f : {0, 1}) {
    check({0, S}, {0, S}, {0, S}, f);
    printf("passed %d: %lld nodes depth %d\n", f, nn[f], maxdepth[f]);
    fflush(stdout);
  }
}
