#pragma once
// Single-argument construction scales a whole number. Pairs are scaled endpoints.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using namespace std;
using LL = long long;
const LL S = 1LL << 26;

struct I {
  LL l, h;

  I(LL a) : l(a * S), h(l) {}

  I(LL a, LL b) : l(a), h(b) {}
};

I operator+(I a, I b) { return {a.l + b.l, a.h + b.h}; }

I operator-(I a, I b) { return {a.l - b.h, a.h - b.l}; }

I operator-(I a) { return {-a.h, -a.l}; }

I operator*(I a, I b) {
  LL p = a.l * b.l, q = a.l * b.h, r = a.h * b.l, t = a.h * b.h;
  return {(min({p, q, r, t}) - (S - 1)) / S, (max({p, q, r, t}) + (S - 1)) / S};
}

I ab(I a) { return {max({a.l, -a.h, 0LL}), max(a.h, -a.l)}; }

LL sinL(LL t) { return (__int128)2 * t * S * S / (S * S + t * t); }

LL cosL(LL t) { return (__int128)(S * S - t * t) * S / (S * S + t * t); }

I sn(I t) { return {sinL(t.l), sinL(t.h) + 1}; }

I cs(I t) { return {cosL(t.h), cosL(t.l) + 1}; }
