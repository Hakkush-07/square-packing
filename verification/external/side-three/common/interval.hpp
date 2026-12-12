#pragma once
// Endpoints are in units of 10^-7, including the one-argument constructor.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
using namespace std;
using N = long long;
constexpr N K = 10000000, H = K / 2;

struct I {
  N l, h;

  I() {}

  I(N x) : l(x), h(x) {}

  I(N l, N h) : l(l), h(h) {}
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
