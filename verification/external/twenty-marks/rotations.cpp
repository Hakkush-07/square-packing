// Exclusion of a tile avoiding all 20 points, on a box of possible centres.
// The first row is normal to the near wall. The origin is translated to
// the centre of the corresponding face of [-.5,.5]^3.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <string>
using namespace std;
using N = long long;
constexpr N K = 10000000, H = K / 2, M = K / 1000;
struct I {
  N l, h;
  I() = default;
  I(N x) : l(x), h(x) {}
  I(N x, N y) : l(x), h(y) {}
  bool cut(I b) {
    l = max(l, b.l);
    h = min(h, b.h);
    return l <= h;
  }
};
I operator+(I a, I b) { return {a.l + b.l, a.h + b.h}; }
I operator-(I a, I b) { return {a.l - b.h, a.h - b.l}; }
I operator-(I a) { return {-a.h, -a.l}; }
I operator*(I a, I b) {
  auto q = {a.l * b.l, a.h * b.l, a.l * b.h, a.h * b.h};
  return {(*min_element(q.begin(), q.end()) - K + 1) / K,
          (*max_element(q.begin(), q.end()) + K - 1) / K};
}
I mag(I a) { return {max({0LL, a.l, -a.h}), max(a.h, -a.l)}; }
N sn(N x) { return (__int128)2 * x * K * K / (K * K + x * x); }
N cs(N x) { return (__int128)(K * K - x * x) * K / (K * K + x * x); }
I S(I a) { return {sn(a.l), sn(a.h) + 1}; }
I C(I a) { return {cs(a.h), cs(a.l) + 1}; }
I signum(int s, I x) { return s == 1 ? x : -x; }
N sq(N a) { return a * a; }
constexpr int Np = 20;
int mode;
constexpr const char *modeName[] = {"C1", "D", "A", "B", "C2"};
struct P {
  N x, y, z;
};
P p[Np];
unsigned closept[Np];
I region[3];
// Express a point in the coordinates of the selected wall, in thousandths.
P wallCoordinates(P a) {
  if (mode == 0 || mode == 4)
    return {a.y - 500, a.x, a.z};
  if (mode == 1)
    return {a.z - 500, a.x, a.y};
  if (mode == 2)
    return {-a.x - 500, a.y, a.z};
  return {a.x - 500, a.y, a.z};
}

bool setup(const char *path) {
  ifstream input(path);
  auto coordinate = [&input](N &value) {
    return (input >> value) && value >= -1500 && value <= 1500;
  };
  for (auto &point : p) {
    P a;
    if (!coordinate(a.x) || !coordinate(a.y) || !coordinate(a.z))
      return false;
    P q = wallCoordinates(a);
    point = {q.x * M, q.y * M, q.z * M};
  }
  for (int i = 0; i < Np; i++)
    for (int j = 0; j < Np; j++)
      if (sq(p[i].x - p[j].x) + sq(p[i].y - p[j].y) + sq(p[i].z - p[j].z) <=
          K * K)
        closept[i] |= 1u << j;

  for (const char *expected : {"A", "B", "C1", "D", "C2"}) {
    string name;
    P lo, hi;
    if (!(input >> name) || name != expected || !coordinate(lo.x) ||
        !coordinate(hi.x) || lo.x > hi.x || !coordinate(lo.y) ||
        !coordinate(hi.y) || lo.y > hi.y || !coordinate(lo.z) ||
        !coordinate(hi.z) || lo.z > hi.z)
      return false;
    if (name == modeName[mode]) {
      lo = wallCoordinates(lo);
      hi = wallCoordinates(hi);
      auto interval = [](N a, N b) { return I(min(a, b) * M, max(a, b) * M); };
      region[0] = interval(lo.x, hi.x);
      region[1] = interval(lo.y, hi.y);
      region[2] = interval(lo.z, hi.z);
    }
  }
  return (input >> ws).eof();
}
struct Box {
  I s[3];
  unsigned lo[3], hi[3];
};
N nodes = 0, assignments = 0;
int depth = 0;
I divide(I x, I a) {
  if (a.l < 0)
    x = -x;
  I den = mag(a);
  return {(x.l * K) / (x.l >= 0 ? den.h : den.l) - 1,
          (x.h * K) / (x.h >= 0 ? den.l : den.h) + 1};
}
struct Problem {
  I X[3], Y[3], Z[3], d[3], bound[3];
  I val[Np][3];
  int det;
  I Az, Bz, Us, Vs;
  bool rec(Box b, unsigned rest) {
    assignments++;
    I x = bound[0], y = bound[1], z = bound[2];
    // Intersect centre bounds using u=Rb and b=transpose(R)u.
    for (int pass = 0; pass < 2; pass++) {
      auto row = [&](I *A, I &u) {
        I v = A[0] * b.s[0] + A[1] * b.s[1] + A[2] * b.s[2];
        if (!u.cut(v))
          return false;
        for (int i = 0; i < 3; i++)
          if (mag(A[i]).l > 1000000) {
            int j = (i + 1) % 3, k = (i + 2) % 3;
            if (!b.s[i].cut(divide(u - A[j] * b.s[j] - A[k] * b.s[k], A[i])))
              return false;
          }
        return true;
      };
      if (!row(X, x) || !row(Y, y) || !row(Z, z))
        return false;
      for (int i = 0; i < 3; i++)
        if (!b.s[i].cut(X[i] * x + Y[i] * y + Z[i] * z))
          return false;
    }
    for (int i = 0; i < 3; i++)
      if (X[i].l > 0) {
        // A positive violation on the near side forces a projected escape.
        auto proj = [&](N py, N pz) {
          for (int j = 0; j < 3; j++)
            if (i != j)
              if (mag(Y[j] * (pz - z) - Z[j] * (py - y)).h * 2 > X[i].l) {
                int m = (j + 1) % 3, l = (j + 2) % 3;
                if (mag(Y[j] * pz - Z[j] * py -
                        signum(det, X[l] * b.s[m] - X[m] * b.s[l]))
                            .h *
                        2 >
                    X[i].l)
                  return true;
              }
          return false;
        };
        for (auto u = b.hi[i]; u; u &= u - 1) {
          int k = __builtin_ctz(u);
          if (p[k].x < 0)
            continue;
          if (i == 0 &&
              (Az * (y - p[k].y) + Bz * (z - p[k].z) - H * X[0] * (Us + Vs))
                      .h <= 0)
            return false;
          if (!proj(p[k].y, p[k].z))
            return false;
          for (auto v = u & (u - 1); v; v &= v - 1) {
            int j = __builtin_ctz(v);
            if (p[j].x < 0)
              continue;
            if (!proj((p[k].y + p[j].y) / 2, (p[k].z + p[j].z) / 2))
              return false;
          }
        }
      }
    // Assign a face to the mark with fewest available choices first.
    int best = 7, id = -1, ms = 0;
    for (unsigned u = rest; u; u &= u - 1) {
      int k = __builtin_ctz(u), m = 0;
      I l = x - p[k].x, h = y - p[k].y, t = z - p[k].z;
      if (sq(mag(l).h) + sq(mag(h).h) + sq(mag(t).h) <= H * H)
        return false;
      for (int i = 0; i < 3; i++) {
        I r = b.s[i] - val[k][i];
        if (r.l >= -H && r.h <= H)
          continue;
        I a = X[i] * l + Y[i] * h + Z[i] * t;
        if (r.h > H && a.h > H && !(b.lo[i] & closept[k])) {
          if (i != 0 || p[k].x < 0 ||
              (Az * h + Bz * t - H * X[0] * (Us + Vs)).h > 0)
            m |= 1 << i;
        }
        if (r.l < -H && a.l < -H && !(b.hi[i] & closept[k]))
          m |= 8 << i;
      }
      if (!m)
        return false;
      int cnt = __builtin_popcount(m);
      if (cnt < best) {
        best = cnt;
        id = k;
        ms = m;
      }
    }
    if (id < 0)
      return true; // orientation intervals need further subdivision
    for (int i = 0; i < 3; i++) {
      if (ms >> i & 1) {
        Box q = b;
        q.hi[i] |= 1u << id;
        q.s[i].l = max(q.s[i].l, val[id][i].l + H);
        if (rec(q, rest ^ (1u << id)))
          return true;
      }
      if (ms >> (3 + i) & 1) {
        Box q = b;
        q.lo[i] |= 1u << id;
        q.s[i].h = min(q.s[i].h, val[id][i].h - H);
        if (rec(q, rest ^ (1u << id)))
          return true;
      }
    }
    return false;
  }
  bool possible(I a, I b, I g, int sy, int sz, int e) {
    I c = C(a), s = S(a), A = signum(sy, C(b)), B = signum(sz, S(b)), U = C(g),
      V = S(g);
    det = e;
    Az = A;
    Bz = B;
    Us = U;
    Vs = V;
    X[0] = c;
    X[1] = s * U;
    X[2] = s * V;
    Y[0] = s * A;
    Y[1] = -c * A * U - signum(e, B * V);
    Y[2] = -c * A * V + signum(e, B * U);
    Z[0] = s * B;
    Z[1] = -c * B * U + signum(e, A * V);
    Z[2] = -c * B * V - signum(e, A * U);
    if (X[0].h < X[1].l)
      return false;
    int j = 0;
    for (I *R : {X, Y, Z}) {
      I span = mag(R[0]) + mag(R[1]) + mag(R[2]);
      d[j] = K - H * span;
      bound[j] = region[j];
      if (!bound[j].cut(
              {-H - d[j].h - (j == 0 ? H : 0), H + d[j].h - (j == 0 ? H : 0)}))
        return false;
      j++;
    }
    Box init{};
    for (int i = 0; i < 3; i++) {
      init.s[i] = X[i] * bound[0] + Y[i] * bound[1] + Z[i] * bound[2];
      for (int k = 0; k < Np; k++)
        val[k][i] = X[i] * p[k].x + Y[i] * p[k].y + Z[i] * p[k].z;
    }
    // Testing just a subset suffices.
    unsigned todo = 0;
    for (int k = 0; k < Np; k++)
      if (p[k].x >= -H)
        todo |= 1u << k;
    return rec(init, todo);
  }
};
void visit(I a, I b, I g, int sy, int sz, int e, int lev = 0) {
  nodes++;
  depth = max(depth, lev);
  if (lev >= 11) {
    Problem q;
    if (!q.possible(a, b, g, sy, sz, e))
      return;
  }
  I v[] = {a, b, g};
  int i = lev % 3;
  I x = v[i];
  N m = (x.l + x.h) / 2;
  if (m == x.l || lev >= 60) {
    printf("FAIL %d %d %d %lld %lld %lld lev%d nodes%lld\n", sy, sz, e, a.l,
           b.l, g.l, lev, nodes);
    exit(1);
  }
  v[i] = I(x.l, m);
  visit(v[0], v[1], v[2], sy, sz, e, lev + 1);
  v[i] = I(m, x.h);
  visit(v[0], v[1], v[2], sy, sz, e, lev + 1);
}
int main(int argc, char **argv) {
  if (argc != 3 || argv[1][0] < '0' || argv[1][0] > '4' || argv[1][1])
    return 2;
  mode = argv[1][0] - '0';
  if (!setup(argv[2])) {
    fprintf(stderr, "Invalid twenty-mark input table.\n");
    return 2;
  }
  for (int sy : {1, -1})
    for (int sz : {1, -1})
      for (int e : {1, -1})
        visit({0, 5200000}, {0, K}, {0, 4150000}, sy, sz, e);
  printf(
      "%s verified. %lld orientation nodes, %lld assignment nodes, depth %d.\n",
      modeName[mode], nodes, assignments, depth);
}
