#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
using namespace std;
using Z = long long;
constexpr Z S = 100000000, H = S / 2;

struct I {
  Z l, h;

  I(Z x = 0) : l(x), h(x) {}

  I(Z x, Z y) : l(x), h(y) { assert(l <= h); }
};

I operator+(I a, I b) { return {a.l + b.l, a.h + b.h}; }

I operator-(I a) { return {-a.h, -a.l}; }

I operator-(I a, I b) { return a + (-b); }

I operator*(I a, I b) {
  auto m = minmax({a.l * b.l, a.l * b.h, a.h * b.l, a.h * b.h});
  return {(m.first - S + 1) / S, (m.second + S - 1) / S};
}

I mag(I a) { return {max({a.l, -a.h, 0LL}), max(a.h, -a.l)}; }

// The cosine of twice the arctangent decreases on [0,1].
I Q(I t) {
  I a = t * t;
  return {max(0LL, ((S - a.h) * S) / (S + a.h)), min(S, ((S - a.l) * S + S + a.l - 1) / (S + a.l))};
}

I T(I t) {
  // 2t/(1+t^2) is increasing on [0,1].
  using W = __int128;
  W lo = W(S) * S + t.l * t.l, hi = W(S) * S + t.h * t.h;
  return {Z(2 * W(S) * S * t.l / lo), Z((2 * W(S) * S * t.h + hi - 1) / hi)};
}

Z leaves = 0;
int deep = 0;

// X,Y are the first two rows, Zed bounds absolute values in the third.
bool test(I a, I b, I c, int sy, int sz) {
  I ca = Q(a), sa = T(a), cb = Q(b), sb = T(b), cc = Q(c), sc = T(c);
  if (sa.l > ca.h || sb.l > (sa * cb).h)
    return true;
  if (sy < 0)
    cc = -cc;
  if (sz < 0)
    sc = -sc;
  I X[3] = {ca * cb, sa * cb, sb};
  I Y[3] = {-sa * cc - ca * sb * sc, ca * cc - sa * sb * sc, cb * sc};
  I Zed[3] = {mag(sa * sc - ca * sb * cc), mag(-ca * sc - sa * sb * cc), mag(cb * cc)};
  for (int i = 0; i < 3; i++) {
    X[i].h = min(S, X[i].h);
    Zed[i].h = min(S, Zed[i].h);
  }
  Z d = min(H, S - (X[0].l + X[1].l + X[2].l) / 2);
  if (d < S / 5)
    return true;
  I t(S / 5, d), u = t - S / 10;
  I vk[3], vt[3], fz[3], ft[3];
  bool any = false;
  for (int i = 0; i < 3; i++) {
    I p = Zed[(i + 1) % 3], q = Zed[(i + 2) % 3];
    // p/2+q/2-pq, taking minimum at corners
    auto rhs = [](Z p, Z q) { return (p + q) / 2 - (p * q + S - 1) / S; };
    Z L = min({rhs(p.l, q.l), rhs(p.h, q.l), rhs(p.l, q.h), rhs(p.h, q.h)});
    if (Zed[i].l >= 996 * S / 1000)
      L = S; // This constraint already follows by Cauchy-Schwarz.
    vk[i] = L;
    vt[i] = Y[i] * u;
    if (mag(vt[i] + X[i] * I(0, 23 * S / 100)).h > L)
      any = true;
    ft[i] = X[i] * t;
    fz[i] = Zed[i] * (13 * S / 100);
  }
  if (!any)
    return true;
  for (int j = 37; j < 47; j++) {
    I y(j * S / 100, (j == 46 ? 60 : j + 1) * S / 100), v = 6 * S / 10 - y;
    bool corner = true;
    for (int i = 0; i < 3; i++)
      if (mag(vt[i] + X[i] * v).h > vk[i].l)
        corner = false;
    if (corner)
      continue;
    if (j == 46)
      return false; // Use only the chord test when y can exceed 0.46.
    bool face = true;
    for (int i = 0; i < 3; i++) {
      if (X[i].l >= 96 * S / 100)
        continue; // The wall disk estimate applies to this column.
      if (mag(ft[i] + Y[i] * y).h + fz[i].h > H)
        face = false;
    }
    if (!face)
      return false;
  }
  return true;
}

void go(I a, I b, I c, int sy, int sz, int dep = 0) {
  if (test(a, b, c, sy, sz)) {
    leaves++;
    deep = max(deep, dep);
    return;
  }
  if (dep > 58) {
    printf("failure at %lld %lld %lld signs %d %d\n", a.l, b.l, c.l, sy, sz);
    exit(1);
  }
  I *q = &a;
  if (b.h - b.l > q->h - q->l)
    q = &b;
  if (c.h - c.l > q->h - q->l)
    q = &c;
  Z m = (q->l + q->h) / 2, h = q->h;
  q->h = m;
  go(a, b, c, sy, sz, dep + 1);
  q->l = m;
  q->h = h;
  go(a, b, c, sy, sz, dep + 1);
}

int main() {
  for (int sy : {-1, 1})
    for (int sz : {-1, 1})
      go({0, H}, {0, H}, {0, S}, sy, sz);
  printf("passed %lld leaves depth %d\n", leaves, deep);
}
