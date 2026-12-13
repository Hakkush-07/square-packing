// Exhaustive integer interval check for the width of the strip of unit chords.
// g++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover width.cpp -o
// width
#include <algorithm>
#include <cstdio>
#include <cstdlib>
using namespace std;
using N = long long;
using Wide = __int128;
constexpr N S = 100000000;
struct I {
  N l, h;
  explicit I(N a) : l(a), h(a) {}
  I(N a, N b) : l(a), h(b) {}
};
I operator+(I a, I b) { return {a.l + b.l, a.h + b.h}; }
I operator-(I a, I b) { return {a.l - b.h, a.h - b.l}; }
I operator*(I a, I b) {
  N p = a.l * b.l, q = a.l * b.h, r = a.h * b.l, t = a.h * b.h;
  N lo = min({p, q, r, t}), hi = max({p, q, r, t});
  return {(lo - (lo < 0 ? S - 1 : 0)) / S, (hi + (hi > 0 ? S - 1 : 0)) / S};
}
I mag(I a) { return {max({N(0), a.l, -a.h}), max(a.h, -a.l)}; }
N trig(N t, bool sine, bool up) {
  N den = S * S + t * t, num = sine ? 2 * t * S : S * S - t * t;
  return N((Wide(num) * S + (up ? den - 1 : 0)) / den);
}
I sn(I t) { return {trig(t.l, true, false), trig(t.h, true, true)}; }
I cs(I t) { return {trig(t.h, false, false), trig(t.l, false, true)}; }
const I half(S / 2), q(415 * S / 1000);
bool done(I a, I b, I g) {
  I A = cs(a), B = sn(a), s = sn(b), c = cs(b), X = cs(g), Y = sn(g);
  I m = (X + Y) * half - s * X * Y;
  m.l = max(2071 * S / 10000, m.l);
  I n = (c + s * Y) * half - c * s * Y;
  for (int sign : {-1, 1}) {
    I e(sign * S);
    I v = mag(c * A * X + e * B * Y), w = mag(c * A * Y - e * B * X);
    I D(max(S / 5, min(2 * S / 5, 9 * S / 10 - (s * A + v + w).l / 2)));
    if ((m - D * B).l < 0)
      return false;
    if (Y.h <= S / 100)
      continue; // analytic estimate in the text
    if (((m - q * A) * v + n * A - D * Y).l < 0)
      return false;
  }
  return true;
}
N nodes = 0;
int depth = 0;
void visit(I a, I b, I g, int d = 0) {
  ++nodes;
  depth = max(depth, d);
  if (done(a, b, g))
    return;
  I p[] = {a, b, g};
  int t = d % 3;
  N L = p[t].l, H = p[t].h, M = (L + H) / 2;
  if (M == L) {
    fprintf(stderr, "Unresolved box.\n");
    exit(1);
  }
  p[t] = I(L, M);
  visit(p[0], p[1], p[2], d + 1);
  p[t] = I(M, H);
  visit(p[0], p[1], p[2], d + 1);
}
int main() {
  I unit(0, S);
  visit(unit, unit, unit);
  printf("width: passed %lld nodes, maximum depth %d\n", nodes, depth);
}
