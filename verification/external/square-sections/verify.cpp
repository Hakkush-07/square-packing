// Square-containing sections in a slab of height five.  C++17 with __int128.
// Read weights.txt from standard input.  See papers/twenty-squares-from-114-cubes.pdf for the
// proof.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using I = int64_t;
using W = __int128;
constexpr I S = 100000000, T = 100000, unit = S / 100;
constexpr I sq(I x) { return x * x; }

// All calls have 0 <= x <= S^2.
I root(I x) {
    I y = 0;
    for (I i = 1LL << 26; i; i >>= 1)
        if (sq(y + i) <= x)
            y += i;
    return y;
}

I ar[501] = {}, ex[501] = {};
vector<pair<I, I>> bonus;

// Suffix moments of the discrete measure on the section heights.
struct Mom {
    I m, t;
    W q;
    Mom operator-(Mom b) const { return {m - b.m, t - b.t, q - b.q}; }
};
Mom suffix[502] = {};
void prepare() {
    for (int i = 500; i >= 0; --i) {
        I z = unit * i;
        Mom f = suffix[i + 1];
        suffix[i] = {f.m + ar[i], f.t + ar[i] * z, f.q + W(ar[i]) * sq(z)};
    }
}
Mom after(I x) { return suffix[min<I>(501, x / unit + 1)]; }

// Support D at (x0,c0) by integrating over just the part of [0,1]
// where z-x0-c0*t is positive. Sum the full and partial intervals separately.
struct Tangent {
    I m, t, d;
    W p, q, r;
    Tangent(I x0, I c0) {
        Mom full = after(x0 + c0), mid = after(x0) - full;
        m = full.m;
        t = full.t;
        d = max<I>(1, sq(c0));
        p = 2 * W(c0) * (mid.q - W(x0) * mid.t);
        q = 2 * W(c0) * (mid.t - x0 * mid.m);
        r = mid.q - 2 * W(x0) * mid.t + W(sq(x0)) * mid.m;
    }
    I lower(I x, I c) const {
        W v = p - q * x - r * c;
        // C++ signed division truncates toward zero.
        return 2 * t - m * (2 * x + c) + (v - (v < 0 ? d - 1 : 0)) / d;
    }
};

// Upper bound on D by integrating each positive part exactly and rounding up.
I upper(I x, I c) {
    Mom f = after(x + c), m = after(x) - f;
    I full = 2 * f.t - f.m * (2 * x + c);
    if (!m.m)
        return full;
    return full + (m.q - 2 * W(x) * m.t + W(sq(x)) * m.m + c - 1) / c;
}

bool enough(I b, I B, I c, I C, I h, I H, I G) {
    I r = (b + B) / 2, s = (c + C) / 2, g = (h + H) / 2;
    I u = root(sq(S) - sq(r) - sq(s));
    Tangent first(g, s), last(g + u + r, s);
    for (I v : {b, B})
        for (I w : {c, C}) {
            I low = root(sq(S) - sq(v) - sq(w));
            I high = (sq(S) - r * v - s * w + u - 1) / u;
            W prod = W(v) * (sq(S) - s * w) - W(r) * (2 * r * v - sq(r));
            for (I f : {h, H}) {
                I d = first.lower(f, w) + last.lower(f + high + v, w) - upper(f + low, w) -
                      upper(f + v, w);
                if (W(d) * S * u < 2 * W(T - G) * prod)
                    return false;
            }
        }
    return true;
}

// Upper bound on the minimum doubled depth needed to place a square.
// Lower and upper endpoints are written in lower and upper case.
I threshold(I a, I A, I b, I B, I c, I C) {
    I L = 10 * S;
    if (a >= 9 * S / 10)
        L = 2 * (B + C);
    if (2 * W(A) * C * S <= W(b) * (sq(S) - sq(C))) {
        I R = root(sq(S) - sq(C));
        W n = 2 * (W(A) * B * S + W(C) * (sq(S) - sq(c)));
        L = min<I>(L, (n + R * S - 1) / (R * S));
    }
    I t = b + c, u = B + C;
    if (W(u) * (sq(S) + 2 * sq(C)) <= 4 * W(c) * sq(S) &&
        2 * W(sq(A)) * sq(u) <= W(2 * sq(S) - sq(u)) * sq(S)) {
        I R = root(sq(S) - (sq(u) + 1) / 2);
        W n = W(A) * max(A * u, (B - c) * S) + W(B) * max(sq(S) - b * t, A * S) +
              W(C) * max(sq(S) - c * t, A * S);
        L = min<I>(L, (n + R * S - 1) / (R * S));
    }
    return L;
}

struct Box {
    array<I, 3> lo, hi;
};
I nodes = 0, emptyCount = 0, accepted = 0, deepest = 0;
void visit(Box q, I level = 0) {
    ++nodes;
    deepest = max(deepest, level);
    auto [b, c, h] = q.lo;
    auto [B, C, H] = q.hi;
    b = max(b, c);
    C = min(C, B);
    if (b > B || c > C || 2 * sq(b) + sq(c) > sq(S)) {
        ++emptyCount;
        return;
    }
    I a = max(b, root(sq(S) - sq(B) - sq(C)));
    I A = min(S, root(sq(S) - sq(b) - sq(c)) + 1);
    if (a > A || 2 * h + a + b + c > 5 * S) {
        ++emptyCount;
        return;
    }
    I lim = threshold(a, A, b, B, c, C), G = 0;
    for (auto [z, y] : bonus)
        if (2 * min(z - H, h + a + b + c - z) >= lim)
            G += y;
    if (enough(b, B, c, C, h, H, G)) {
        ++accepted;
        return;
    }
    int i = 0;
    for (int j = 1; j < 3; ++j)
        if (q.hi[j] - q.lo[j] > q.hi[i] - q.lo[i])
            i = j;
    I m = (q.hi[i] + q.lo[i]) / 2;
    if (m == q.lo[i] || level >= 88) {
        cerr << "Unresolved box\n";
        exit(1);
    }
    Box left = q;
    left.hi[i] = m;
    q.lo[i] = m;
    visit(left, level + 1);
    visit(q, level + 1);
}

int main() {
    I i, x, y, X = 0, Y = 0;
    while (cin >> ws && cin.peek() != EOF) {
        if (!(cin >> i >> x >> y) || i < 0 || i > 250 || x < 0 || y < 0 || x > T || y > T)
            return 1;
        for (I j : {i, 500 - i}) {
            ar[j] += x;
            ex[j] += y;
            X += x;
            Y += y;
            if (X > 410624 || Y > 59600)
                return 1;
        }
    }
    if (X != 410624 || Y != 59600)
        return 1;
    cout << "Area " << X << "/" << T << "   square " << Y << "/" << T << "\n";
    for (I m : {19, 20, 22, 24})
        cout << "m = " << m << "   bound at side five = " << 25 * X + m * Y << "/" << T << "\n";
    for (I j = 0; j <= 500; ++j)
        if (ex[j])
            bonus.emplace_back(j * unit, ex[j]);
    I score = 1000000000, arg = 0;
    for (I j = 0; j <= 200; ++j) {
        I v = 998 * (j == 0 ? ar[100] : min(ar[j], ar[j + 100]));
        for (int k = 1; k < 100; ++k)
            v += 1000 * (ar[j + k] + ex[j + k]);
        if (v < score) {
            score = v;
            arg = j;
        }
    }
    if (score < 1000 * T)
        return 1;
    cout << "Least phase " << score << "/" << 1000 * T << " at j = " << arg << "\n";
    prepare();
    visit({{S / 1000, 0, 0}, {71 * unit, 58 * unit, 2 * S}});
    cout << "Boxes " << nodes << "   excluded " << emptyCount << "   certified " << accepted
         << "   depth " << deepest << "\n";
    if (nodes != 2 * (emptyCount + accepted) - 1)
        return 1;
    cout << "PASS\n";
}
