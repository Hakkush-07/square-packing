#pragma once
#include "interval.hpp"

// Point coordinates in the tables are in thousandths.
struct P {
  N x, y, z;

  constexpr P(N a, N b, N c) : x(a * (K / 1000)), y(b * (K / 1000)), z(c * (K / 1000)) {}
};

N dst(P x, P y) {
  return (x.x - y.x) * (x.x - y.x) + (x.y - y.y) * (x.y - y.y) + (x.z - y.z) * (x.z - y.z);
}

// In each intrinsic coordinate the anchor lies in [l,h]. The low and
// high masks record points assigned to miss the corresponding side.
struct Box {
  N l[3], h[3];
  unsigned long long high[3], low[3];
};

N nodes = 0, nt = 0;
int dep = 0;

struct Search {
  I X[3], Y[3], Z[3], val[64][3];
  unsigned long long block[64];

  bool orient(I a, I b, I g, int sx, int sy, int e) {
    I c = C(a), s = S(a), A = signum(sx, C(b)), B = signum(sy, S(b)), U = C(g), V = S(g);
    Y[0] = c;
    Y[1] = s * U;
    Y[2] = s * V;
    X[0] = s * A;
    X[1] = -c * A * U - signum(e, B * V);
    X[2] = -c * A * V + signum(e, B * U);
    Z[0] = s * B;
    Z[1] = -c * B * U + signum(e, A * V);
    Z[2] = -c * B * V - signum(e, A * U);
    if (Y[0].h < Y[1].l)
      return false;

    return true;
  }

  // A pair at distance <= 1 cannot violate opposite faces of a closed cube.
  void prepare(const P *pts, int n) {
    for (int k = 0; k < n; k++) {
      block[k] = 0;
      for (int j = 0; j < n; j++)
        if (dst(pts[k], pts[j]) <= K * K)
          block[k] |= 1ULL << j;
      for (int i = 0; i < 3; i++)
        val[k][i] = X[i] * pts[k].x + Y[i] * pts[k].y + Z[i] * pts[k].z;
    }
  }

  // Intersect with bounds from the world coordinates, using both the
  // inverse transform and each scalar equation with a safe divisor.
  bool narrow(Box &b, I x, I y, I z) {
    for (int i = 0; i < 3; i++) {
      I q = X[i] * x + Y[i] * y + Z[i] * z;
      b.l[i] = max(b.l[i], H - q.h);
      b.h[i] = min(b.h[i], H - q.l);
      if (b.l[i] > b.h[i])
        return false;
      auto tighten = [&](I *A, I v) {
        I rhs = v;
        for (int j = 0; j < 3; j++)
          if (j != i)
            rhs = rhs - A[j] * (H - I(b.l[j], b.h[j]));
        if (mag(A[i]).l < 100)
          return;
        if (A[i].l < 0) {
          rhs = -rhs;
        }
        I den = mag(A[i]);
        N l = (rhs.l * K) / (rhs.l >= 0 ? den.h : den.l) - 1,
          h = (rhs.h * K) / (rhs.h >= 0 ? den.l : den.h) + 1;
        b.l[i] = max(b.l[i], H - h);
        b.h[i] = min(b.h[i], H - l);
      };
      tighten(X, x);
      tighten(Y, y);
      tighten(Z, z);
      if (b.l[i] > b.h[i])
        return false;
    }

    return true;
  }

  // Test assigned points and their midpoints against the projected face.
  bool projected(const Box &b, const P *pts, I y, I z) const {
    for (int i = 0; i < 3; i++)
      if (mag(X[i]).l > 9000000LL) {
        auto v = X[i].l > 0 ? b.low[i] : b.high[i];
        if (v) {
          auto test = [&](N py, N pz) {
            I dy = py - y, dz = pz - z;
            for (int j = 0; j < 3; j++)
              if (i != j) {
                auto p = mag(Y[j] * dz - Z[j] * dy);
                if (p.h > mag(X[i]).l / 2)
                  return true;
              }
            return false;
          };
          for (auto bits = v; bits; bits &= bits - 1) {
            int k = __builtin_ctzll(bits);
            if (pts[k].x < 0)
              continue;
            if (!test(pts[k].y, pts[k].z))
              return false;
            for (auto sub = bits & (bits - 1); sub; sub &= sub - 1) {
              int j = __builtin_ctzll(sub);
              if (pts[j].x < 0)
                continue;
              if (!test((pts[k].y + pts[j].y) / 2, (pts[k].z + pts[j].z) / 2))
                return false;
            }
          }
        }
      }

    return true;
  }

  // Branch on the unassigned point with fewest possible violated sides.
  // A complete assignment survives, so the orientation must be split.
  template <class Allowed, class Recurse>
  bool branch(const Box &b, int n, Allowed allowed, Recurse recurse) const {
    int best = 7, kbest = -1, ms = 0;
    for (int k = 0; k < n; k++) {
      bool ok = false;
      int mask = 0;
      for (int i = 0; i < 3; i++) {
        if ((b.high[i] >> k & 1) || (b.low[i] >> k & 1)) {
          ok = true;
          break;
        }
        I q = val[k][i];
        if (q.l < 0 && b.l[i] + q.l < 0 && !(block[k] & b.high[i]) && allowed(k, i, q, false))
          mask |= 1 << i;
        if (q.h > 0 && b.h[i] + q.h > K && !(block[k] & b.low[i]) && allowed(k, i, q, true))
          mask |= 8 << i;
      }
      if (ok)
        continue;
      if (!mask)
        return false;
      int count = __builtin_popcount(mask);
      if (count < best) {
        best = count;
        kbest = k;
        ms = mask;
      }
    }
    if (kbest < 0)
      return true;
    int k = kbest;
    for (int i = 0; i < 3; i++) {
      if (ms >> i & 1) {
        Box t = b;
        t.h[i] = min(t.h[i], -val[k][i].l);
        t.low[i] |= 1ULL << k;
        if (recurse(t))
          return true;
      }
      if (ms >> (i + 3) & 1) {
        Box t = b;
        t.l[i] = max(t.l[i], K - val[k][i].h);
        t.high[i] |= 1ULL << k;
        if (recurse(t))
          return true;
      }
    }
    return false;
  }
};

// Each sign choice starts at the full half-angle box. Every split covers
// both closed halves. An unresolved terminal interval is an error.
template <class Problem> void visit(I a, I b, I g, int sx, int sy, int e, int depth = 0) {
  nodes++;
  dep = max(dep, depth);
  if (depth >= Problem::start) {
    Problem q;
    if (!q.possible(a, b, g, sx, sy, e))
      return;
  }
  I l[] = {a, b, g};
  int i = depth % 3;
  I p = l[i];
  N m = (p.l + p.h) / 2;
  if (m == p.l || depth >= Problem::limit) {
    fprintf(stderr, "Unresolved box.\n");
    exit(1);
  }
  l[i] = I(p.l, m);
  visit<Problem>(l[0], l[1], l[2], sx, sy, e, depth + 1);
  l[i] = I(m, p.h);
  visit<Problem>(l[0], l[1], l[2], sx, sy, e, depth + 1);
}

template <class Problem> void check_signs() {
  for (int sx : {1, -1})
    for (int sy : {1, -1})
      for (int e : {1, -1})
        visit<Problem>({0, 52 * K / 100}, {0, K}, {0, 415 * K / 1000}, sx, sy, e);
}
