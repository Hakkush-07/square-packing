#include "../common/interval.hpp"

I sq(I a) { return a * a; }

I inv1(I t) { return {K * K / (K + t.h), K * K / (K + t.l) + 1}; }

N orient = 0, slope = 0;
int dep = 0;

bool good(I a, I b, I g) {
  const I p = S(b), q = C(b), h = S(g), r = C(g), s = S(a), c = C(a);
  if (p.h <= K / 250 && h.h <= K / 250)
    return true;
  const I hh = sq(h), rr = sq(r), pp = sq(p), qq = sq(q);
  const I f = c * p * h + mag(c * p * r - q * h), j = c * p * (r - h) + q * h;
  const I D = h - 2600000LL * p - (16000000LL * s + 2000000LL * c * mag(p - q)) * r * h +
              2000000LL * (q * hh - p * rr) - (K + qq) * hh * inv1(r) + sq(pp * inv1(q)) +
              q * (s * p + min(f.l, j.l));
  return D.l >= 0;
}

void check(I a, I b, I g, int depth = 0) {
  ++orient;
  dep = max(dep, depth);
  if (good(a, b, g))
    return;
  I t[] = {a, b, g};
  int i = depth % 3;
  auto l = t[i].l, u = t[i].h, m = (l + u) / 2;
  if (m == l) {
    printf("unresolved %lld %lld %lld\n", a.l, b.l, g.l);
    exit(1);
  }
  t[i] = I(l, m);
  check(t[0], t[1], t[2], depth + 1);
  t[i] = I(m, u);
  check(t[0], t[1], t[2], depth + 1);
}

void line(I a) {
  ++slope;
  auto s = S(a), c = C(a);
  I D = s - 4800000LL + c * (9800000LL - 16000000LL * s - 2000000LL * c);
  if (D.l >= 0)
    return;
  auto l = a.l, u = a.h, m = (l + u) / 2;
  if (m == l) {
    printf("slope unresolved\n");
    exit(1);
  }
  line({l, m});
  line({m, u});
}

int main() {
  line({0, K});
  check({0, K}, {0, K}, {0, 415 * K / 1000});
  printf("junction: %lld slope nodes, %lld orientation nodes, depth %d\n", slope, orient, dep);
}
