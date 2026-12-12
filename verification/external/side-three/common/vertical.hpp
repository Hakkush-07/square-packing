#pragma once
// Vertical components in decreasing order. The two tests differ in their
// choice of upper points and forbidden lower points, not in this traversal.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
using namespace std;
using N = long long;
using Wide = __int128;
constexpr N S = 100000000;  // one unit
constexpr N per = S / 1000; // one thousandth

struct I {
  N l, h;

  I() : l(0), h(0) {}

  explicit I(N t) : l(t), h(t) {}

  I(N x, N y) : l(x), h(y) {}
};

I operator+(I a, I b) { return {a.l + b.l, a.h + b.h}; }

I operator-(I a, I b) { return {a.l - b.h, a.h - b.l}; }

I operator-(I a) { return {-a.h, -a.l}; }

I operator*(I a, I b) {
  N p = a.l * b.l, q = a.l * b.h, r = a.h * b.l, t = a.h * b.h;
  N m = min({p, q, r, t}), M = max({p, q, r, t});
  return {(m - (m < 0 ? S - 1 : 0)) / S, (M + (M > 0 ? S - 1 : 0)) / S};
}

I signmul(int e, I x) { return e == 1 ? x : -x; }

I mag(I a) { return {max({N(0), a.l, -a.h}), max(a.h, -a.l)}; }

N trig(N t, bool sine, bool ceil) {
  N den = S * S + t * t, num = sine ? 2 * t * S : S * S - t * t;
  return N((Wide(num) * S + (ceil ? den - 1 : 0)) / den);
}

I sn(I a) { return {trig(a.l, true, false), trig(a.h, true, true)}; }

I cs(I a) { return {trig(a.h, false, false), trig(a.l, false, true)}; }

const I one(S), half(S / 2), zero(0);

struct VerticalFrame {
  I X[3], Y[3], Z[3], D[2];
  int det;

  VerticalFrame(I a, I b, I g, int sx, int sy, int e) : det(e) {
    I c = cs(a), s = sn(a), A = signmul(sx, cs(b)), B = signmul(sy, sn(b));
    I U = cs(g), V = sn(g);
    X[0] = s * A;
    X[1] = -c * A * U - signmul(e, B * V);
    X[2] = -c * A * V + signmul(e, B * U);
    Y[0] = s * B;
    Y[1] = -c * B * U + signmul(e, A * V);
    Y[2] = -c * B * V - signmul(e, A * U);
    Z[0] = c;
    Z[1] = s * U;
    Z[2] = s * V;
    D[0] = one - half * (mag(X[0]) + mag(X[1]) + mag(X[2]));
    D[1] = one - half * (mag(Y[0]) + mag(Y[1]) + mag(Y[2]));
  }

  // Eliminate the centre height for distinct upper and lower columns.
  I common(int f, int j, I u, I v) const {
    if (f == j)
      return zero; // Repeated column uses a separate cut.
    int o = 3 - f - j, e = ((j - f + 3) % 3 == 1 ? det : -det);
    return (Z[j] - half) * Z[f] - half * Z[j] + signmul(e, Y[o] * u - X[o] * v);
  }
};

template <class Test> struct Subdivision {
  N nodes = 0;
  int depth = 0;

  void visit(I a, I b, I g, int sx, int sy, int e, int level) {
    ++nodes;
    depth = max(depth, level);
    if (Test(a, b, g, sx, sy, e).ruled_out())
      return;
    I param[] = {a, b, g};
    I &x = param[level % 3];
    N L = x.l, R = x.h, M = (L + R) / 2;
    if (M == L) {
      fprintf(stderr, "Unresolved parameter box.\n");
      exit(1);
    }
    x = I(L, M);
    visit(param[0], param[1], param[2], sx, sy, e, level + 1);
    x = I(M, R);
    visit(param[0], param[1], param[2], sx, sy, e, level + 1);
  }

  void run(const char *label) {
    for (int sx : {-1, 1})
      for (int sy : {-1, 1})
        for (int e : {-1, 1}) {
          N before = nodes;
          visit(I(0, 520 * per), I(0, S), I(0, 415 * per), sx, sy, e, 0);
          printf("signs %2d %2d %2d: %lld nodes\n", sx, sy, e, nodes - before);
          fflush(stdout);
        }

    printf("%s: passed %lld nodes, maximum depth %d\n", label, nodes, depth);
  }
};
