// Square packing for k^2-9, sides 17–23 and 25. Adapted from Joost de Winter's s161_proof/verify.cpp.
// Copyright (c) 2026 Joost de Winter. MIT license, see LICENSE.
// See PROOF.md for the argument and README.md for replay instructions.
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <thread>
#include <utility>
#include <vector>
using namespace std;
typedef long long Int;
typedef __int128 Big;
static_assert(sizeof(Int) == 8 && (-1LL >> 1) == -1, "requires arithmetic right shift");

static const Int ONE = 1LL << 40;
// Directions (a,b): both axes at the ends and the seven rays of Section 2 in between.
static const int A[9] = {1, 8, 4, 2, 1, 1, 1, 1, 0};
static const int B[9] = {0, 1, 1, 1, 1, 2, 4, 8, 1};
static const int LOG_A[9] = {0, 3, 2, 1, 0, 0, 0, 0, 0};
static const int LENGTH[9] = {0, 571, 292, 159, 100, 159, 292, 571, 0}; // 100 sqrt((a^2+b^2)/2), rounded up

static Big divLow(Big a, Big b) {
    if (b < 0) {
        a = -a;
        b = -b;
    }
    Big q = a / b;
    return q * b > a ? q - 1 : q;
}
static Big divUp(Big a, Big b) {
    return -divLow(-a, b);
}
static Big unit(Big a) {
    return a >> 40;
} // division by 2^40, low
static Big rootLow(Big n) {
    Big r = (Big)__builtin_sqrtl((long double)n);
    while (r * r > n) r--;
    while ((r + 1) * (r + 1) <= n) r++;
    return r;
}

// ---------------------------------------------------------------- the table (Section 2)
struct Piece {
    Int from, to, w;
};                        // weight w per unit of length on [from,to]
struct Shift {            // one shift on one line, with the pieces that use it
    bool zero;            // f = 0
    Int F[2][9];          // 128 f:  F[0] at the vectors (a,b),  F[1] at (-a,b)
    Int G[2][9];          // f/a in units 2^-40
    vector<Int> weight;   // weight per piece of the grid, 0 where the shift is not used
    vector<Piece> pieces; // the same weight written as a sum of constants on intervals
    Int first, last;      // all pieces lie in [first,last]
};
struct Line {
    int number;
    Int height;
    vector<Shift> shifts;
};
static int K, U;             // side of the board, positions in the table are multiples of 1/U
static vector<int> pieceEnd; // ends of the pieces, in units 1/U
static vector<Int> endAt;    // the same in units 2^-40, rounded down
static vector<Line> lines;
static Int need; // the threshold

// ---------------------------------------------------------------- charts and boxes (Sections 4 and 5)
struct Chart {
    Int a0, b0, a1, b1;
    bool near;
    int critical;
}; // (1-l)(a0+b0 t) + l(a1+b1 t); near: around a critical number
struct Box {
    int cx, cy;
    Int x0, x1, y0, y1, t0, t1;
};
static vector<Chart> chart;
static vector<Box> start;

static Int Rlow(Int t) {
    return (Int)((Big)(ONE + t) * ONE / (2 * (rootLow((Big)ONE * ONE + (Big)t * t) + 1)));
}

// Eight numbers, one for each corner of a box: half[e] belongs to the slope T[e], and in it bit 0 = x part,
// bit 1 = y part.
typedef Int Eight __attribute__((vector_size(64)));
static inline Eight each(Int a, Int b) {
    return Eight{a, a, a, a, b, b, b, b};
}
static inline Eight ends(const Int *a) {
    return each(a[0], a[1]);
}
static inline Eight smaller(Eight a, Eight b) {
    return a < b ? a : b;
}
static inline Eight larger(Eight a, Eight b) {
    return a > b ? a : b;
}
static inline Int least(Eight a) {
    Int m = a[0];
    for (int i = 1; i < 8; i++) m = min(m, a[i]);
    return m;
}
static inline Int most(Eight a) {
    return -least(-a);
}
static inline Int sum(Eight a) {
    Int s = 0;
    for (int i = 0; i < 8; i++) s += a[i];
    return s;
}

// A length tick is 2^-26. Densities use 2^24 (2^25 for side 20).
static Int creditUnit;
static Int corner; // 9.5 on sides 22 and 23, zero otherwise
static bool finePoints() {
    return K <= 19 || K >= 23;
}

// Outward bounds for an entire centre rectangle, in fortieths of a unit.
using Rect = array<int, 6>;
static thread_local Rect hull;
using Demands = map<Rect, Int>;
static thread_local Demands requests;
static Int value(const Box &b, int &site) {
    site = -1;
    const Chart &cx = chart[b.cx], &cy = chart[b.cy];
    const Int T[2] = {b.t0, b.t1}, delta = b.t1 - b.t0;
    if (T[1] < (ONE >> 16) || (T[0] && (T[0] < (ONE >> 16) || T[1] > 2 * T[0]))) return 0;
    const bool small = b.t0 == 0; // Section 5

    // The cones that contain the directions (1,t) and (t,1) for the whole range of slopes.
    int flat = 0, steep = 0;
    while (flat < 7 && B[flat + 1] * ONE <= T[0] * A[flat + 1]) flat++;
    while (steep < 7 && B[steep + 1] * T[1] <= A[steep + 1] * ONE) steep++;
    if (B[flat] * ONE > T[0] * A[flat] || B[flat + 1] * ONE < T[1] * A[flat + 1]) return false;
    if (A[steep] * ONE < T[1] * B[steep] || A[steep + 1] * ONE > T[0] * B[steep + 1]) return false;
    if (small && (steep != 7 || T[1] > ONE / 128 || T[1] < ONE >> 16)) return false;
    const int logarithm[5] = {0, 0, 1, 0, 2}; // the determinants below are 1, 2 or 4
    const int flatLog = 7 + logarithm[A[flat] * B[flat + 1] - B[flat] * A[flat + 1]],
              steepLog = 7 + logarithm[A[steep] * B[steep + 1] - B[steep] * A[steep + 1]];

    // For both ends of the range of slopes: r = sqrt(1+t^2), R, the half widths H/a, and the numbers with
    // which the shift is computed: f(1,t) = (F[flat] f1 + F[flat+1] f2) / 2^flatLog, and f(t,1)/t in the
    // same way with s1 and s2.
    Int r[2], Rl[2], Ru[2], H[2][2][9], f1[2], f2[2], s1[2], s2[2], inverse[2] = {0, 0}, half[2] = {0, 0},
                                                                    guard[2] = {0, 0}, rUp = 0;
    for (int e = 0; e < 2; e++) {
        const Int t = T[e];
        const Big n = (Big)ONE * ONE + (Big)t * t;
        r[e] = (Int)rootLow(n);
        rUp = (Big)r[e] * r[e] == n ? r[e] : r[e] + 1;
        Rl[e] = (Int)divLow((Big)(ONE + t) * ONE, 2 * (Big)rUp);
        Ru[e] = (Int)divUp((Big)(ONE + t) * ONE, 2 * (Big)r[e]);
        for (int i = 1; i <= 7; i++) {
            const Int a = A[i], c = B[i], p = c * ONE - a * t, q = a * ONE - c * t, p0 = c * ONE - a * T[0],
                      q0 = a * ONE - c * T[0];
            if ((p0 < 0 && p > 0) || (p0 > 0 && p < 0) || (q0 < 0 && q > 0) || (q0 > 0 && q < 0))
                return false; // b-at and a-bt keep their signs
            H[e][0][i] = (Int)divLow((Big)(a * ONE + c * t + abs(p)) * ONE, 2 * a * (Big)rUp);
            H[e][1][i] = (Int)divLow((Big)(c * ONE + a * t + abs(q)) * ONE, 2 * a * (Big)rUp);
        }
        f1[e] = B[flat + 1] * ONE - A[flat + 1] * t;
        f2[e] = A[flat] * t - B[flat] * ONE;
        if (small) {
            s1[e] = ONE;
            s2[e] = 0;
            continue;
        } // f(t,1)/t = f(1,8)
        inverse[e] = (Int)((Big)ONE * ONE / t);
        half[e] = (Int)((Big)r[e] * ONE / (2 * (Big)t));
        guard[e] = 16 * (inverse[e] >> 40) + 64;
        s1[e] = B[steep + 1] * ONE - A[steep + 1] * inverse[e];
        s2[e] = A[steep] * inverse[e] - B[steep] * ONE;
    }

    // Corrections of Section 4. bow: the factor delta^2 / (4 t0^3) for the directions (+-t,1).
    const Big delta2 = divUp((Big)delta * delta, ONE), bend = min((Big)2 * T[1], (Big)ONE * 65 / 100 + 1);
    Int listLoss[9];
    for (int i = 1; i <= 7; i++)
        listLoss[i] = (Int)divUp(divUp(delta2 * bend, ONE) * LENGTH[i], (Big)800 * A[i]) + 42;
    const Int bow =
        small ? 0 : (Int)divUp(divUp(divUp((Big)delta * ONE, T[0]) * delta, T[0]) * ONE, (Big)4 * T[0]);
    const Int steepness =
        small ? 16 : max((Int)64, (16 * ONE + T[1] - 1) / T[1]); // the constant C of Section 4
    auto loss = [&](Int a) { return a <= 0 ? 0 : (Int)((Big)a * bow >> 40) + 3; };

    // The corners: centre (X,Y), its value at t = 0 and its slope. Errors stay below 4 units.
    Eight X{}, Y{}, X0{}, Y0{}, Xs{}, Ys{};
    for (int p = 0; p < 8; p++) {
        const Int l = p & 1 ? b.x1 : b.x0, m = p & 2 ? b.y1 : b.y0, t = T[p >> 2];
        X0[p] = (Int)unit((Big)(ONE - l) * cx.a0 + (Big)l * cx.a1);
        Xs[p] = (Int)unit((Big)(ONE - l) * cx.b0 + (Big)l * cx.b1);
        X[p] = X0[p] + (Int)unit((Big)Xs[p] * t);
        Y0[p] = (Int)unit((Big)(ONE - m) * cy.a0 + (Big)m * cy.a1);
        Ys[p] = (Int)unit((Big)(ONE - m) * cy.b0 + (Big)m * cy.b1);
        Y[p] = Y0[p] + (Int)unit((Big)Ys[p] * t);
    }

    // Optional point selector. The coordinate hull is within 11/32 in each
    // coordinate of (i/2,j/2), so it is inside the tile's inscribed disk.
    const Int xmin = least(X) - 8, xmax = most(X) + 8, ymin = least(Y) - 8, ymax = most(Y) + 8;
    const int i = (xmin + xmax + ONE / 2) / ONE, j = (ymin + ymax + ONE / 2) / ONE;
    const Int lim = 11 * (ONE / 32);
    if (i >= 0 && i <= K && j >= 0 && j <= K && xmin >= i * (ONE / 2) - lim &&
        xmax <= i * (ONE / 2) + lim && ymin >= j * (ONE / 2) - lim && ymax <= j * (ONE / 2) + lim)
        site = min(i, j) * 27 + max(i, j);

    if (finePoints() && site >= 0) {
        hull = {int(divLow(40 * xmin, ONE)),
                int(divUp(40 * xmax, ONE)),
                int(divLow(40 * ymin, ONE)),
                int(divUp(40 * ymax, ONE)),
                0,
                0};
        if (K != 23) {
            hull[4] = int(divLow(128 * T[0], ONE));
            hull[5] = int(divUp(128 * T[1], ONE));
        }
    }
    // The driver checks the inherited rows, point weights and threshold.
    // R is increasing, so Ru[1] bounds both coordinate half-widths.
    if (corner && max(xmax, ymax) + Ru[1] <= corner) return need;
    Eight total = each(0, 0);
    const Int side = K * ONE, middle = side / 2, reach = max(Ru[0], Ru[1]) + 8, FAR = 1LL << 56;
    for (int g = 0; g < 8; g++) { // the eight images of the tile
        const bool swapped = g & 4, flipped = g & 2;
        const Chart &cv = swapped ? cx : cy;
        Eight u = swapped ? Y : X, v = swapped ? X : Y, v0 = swapped ? X0 : Y0,
              vs = swapped ? Xs : Ys; // centre (u,v)
        if (g & 1) u = -u + side;
        if (flipped) {
            v = -v + side;
            v0 = -v0 + side;
            vs = -vs;
        }
        const int kind =
            (swapped + (g & 1) + flipped) & 1;     // 0: normals (1,t),(-t,1);  1: normals (-1,t),(t,1)
        const int qFlat = kind, qSteep = 1 - kind; // 0: direction (a,b), 1: direction (-a,b)
        const Int uMin = least(u), uMax = most(u), vMin = least(v), vMax = most(v), v0Min = least(v0),
                  v0Max = most(v0);
        if (vMin - reach > middle || uMin - reach > middle) continue;
        const Int flatLoss =
            (Int)divUp(delta2 * (ONE / 2 + 2 * (Big)max(abs(cv.b0), abs(cv.b1))), (Big)8 * ONE) + 20;
        const int critical = cv.near ? (flipped ? K * U - cv.critical : cv.critical) : 0;
        Eight vOver = each(0, 0); // v/t
        if (!small)
            for (int p = 0; p < 8; p++) vOver[p] = (Int)unit((Big)v[p] * inverse[p >> 2]);

        for (const Line &line : lines) {
            const Int h = line.height;
            if (h < vMin - reach || h > vMax + reach) continue;
            enum { INSIDE, TOP, BOTTOM } place = INSIDE; // Section 5 only
            if (small) {
                if (cv.near) {
                    const int twice = 2 * (line.number - critical);
                    if (twice == U)
                        place = TOP;
                    else if (twice == -U)
                        place = BOTTOM;
                    else if (twice > U || twice < -U)
                        continue;
                } else if (h - v0Min > ONE / 2 + 4 || h - v0Max < -ONE / 2 - 4)
                    continue;
            }

            // Right and left ends of Section 3 without the shift, for the directions (+-1,t), (+-t,1) and the
            // 14 vectors.
            const Eight d = -v + h;
            Eight dt{}, flatRight, flatLeft, steepRight{}, steepLeft{}, meets;
            Eight right1[8], right2[8], left1[8], left2[8];
            for (int p = 0; p < 8; p++) dt[p] = (Int)unit((Big)d[p] * T[p >> 2]);
            const Eight mFlat = qFlat ? dt : -dt, r2 = ends(r) >> 1;
            flatRight = mFlat + r2 - flatLoss;
            flatLeft = mFlat - r2 + flatLoss;
            if (!small) {
                Eight over{};
                for (int p = 0; p < 8; p++) over[p] = (Int)unit((Big)h * inverse[p >> 2]) - vOver[p];
                const Eight m = qSteep ? over : -over;
                steepRight = m + ends(half) - ends(guard);
                steepLeft = m - ends(half) + ends(guard);
                meets = ends(Rl) - larger(d, -d) - 8;
            } else if (place == INSIDE) {
                for (int p = 0; p < 8; p++) {
                    const Int d0 = qSteep ? h - v0[p] : v0[p] - h, m = qSteep ? -vs[p] : vs[p];
                    steepRight[p] = m + (Int)divLow((Big)(ONE / 2 + d0 - 4) * ONE, T[1]) - 16;
                    steepLeft[p] = m - (Int)divLow((Big)(ONE / 2 - d0 - 4) * ONE, T[1]) + 16;
                }
                meets = each(0, 0);
            } else {
                const Eight m = qSteep ? -vs : vs,
                            rest = each(0, (T[1] - (T[1] >> 16) - 1) / 4 - 2); // below (r-1)/(2t)
                const bool rightEnd = !qSteep == (place == TOP);
                steepRight = rightEnd ? m + rest - 16 : each(FAR, FAR);
                steepLeft = rightEnd ? each(-FAR, -FAR) : m - rest + 16;
                meets = each(ONE / 2 - 9, ONE / 2 - 9 - (65 * T[1] >> 8)) +
                        (place == TOP ? vs : -vs); // R - |d| divided by t
            }
            for (int i = 1; i <= 7; i++) {
                const Eight m1 = (-d * B[i]) >> LOG_A[i], m2 = (d * B[i]) >> LOG_A[i],
                            h1 = each(H[0][kind][i], H[1][kind][i]),
                            h2 = each(H[0][1 - kind][i], H[1][1 - kind][i]);
                right1[i] = m1 + h1 - listLoss[i];
                right2[i] = m2 + h2 - listLoss[i];
                left1[i] = m1 + 1 - h1 + listLoss[i];
                left2[i] = m2 + 1 - h2 + listLoss[i];
            }
            const bool crosses = least(meets) >= 0; // the line meets the tile in the whole box
            const Eight cap = meets * steepness;
            const Int plus = h - v0Min + rUp / 2 + 10, minus = v0Max - h + rUp / 2 + 10;

            for (const Shift &s : line.shifts) {
                if (s.first > uMax + reach || s.last < uMin - reach) continue;
                const Int *ff = s.F[qFlat], *fs = s.F[qSteep];
                Int fFlat[2], fSteep[2];
                for (int e = 0; e < 2; e++) {
                    fFlat[e] = (ff[flat] * f1[e] + ff[flat + 1] * f2[e]) >> flatLog;
                    fSteep[e] = (fs[steep] * s1[e] + fs[steep + 1] * s2[e]) >> steepLog;
                }
                const Int f0 = (fs[steep + 1] * A[steep] - fs[steep] * A[steep + 1]) *
                               (ONE >> steepLog); // f(t,1) continued to t = 0
                const Int lossPlus = loss(plus + f0), lossMinus = loss(minus - f0);
                const Eight a = ends(fFlat), c = ends(fSteep);
                Eight right = smaller(
                    ends(Rl), smaller(flatRight + (qFlat ? a : -a),
                                      steepRight + (qSteep ? c : -c) - (qSteep ? lossPlus : lossMinus)));
                Eight left = larger(
                    -ends(Ru), larger(flatLeft + (qFlat ? a : -a),
                                      steepLeft + (qSteep ? c : -c) + (qSteep ? lossMinus : lossPlus)));
                if (!s.zero)
                    for (int i = 1; i <= 7; i++) {
                        right = smaller(right, smaller(right1[i] - s.G[0][i], right2[i] + s.G[1][i]));
                        left = larger(left, larger(left1[i] - s.G[0][i], left2[i] + s.G[1][i]));
                    }
                const Eight lo = left + u + 8, hi = right + u - 8;
                if (least(smaller(hi, -lo + middle)) < -4 * ONE)
                    continue; // 0 is used for the whole box; keeps the numbers below small
                for (const Piece &c : s.pieces) {
                    Eight l = smaller(hi, each(c.to, c.to)) - larger(lo, each(c.from, c.from)) - 2;
                    if (!s.zero && !crosses) l = smaller(l, cap);
                    if (sum(l) <= 0) continue;         // 0 is used for the whole box
                    total = total + ((l >> 14) * c.w); // no overflow: see Section 7
                }
            }
        }
    }
    return least(total);
}

static bool halve(const Box &b, int direction, Box &p, Box &q) {
    p = q = b;
    Int *end = direction == 0   ? &p.x1
               : direction == 1 ? &p.y1
                                : &p.t1,
        *begin = direction == 0   ? &q.x0
                 : direction == 1 ? &q.y0
                                  : &q.t0;
    if (*end - *begin < 8192) return false; // no part of a box is shorter than 2^-28
    const Int mid = *begin + (*end - *begin) / 2;
    *end = *begin = mid;
    return true;
}
// ---------------------------------------------------------------- reading the table
static bool readTable(const char *name, int &n, Int &tn, Int &td, Int &W, Big &mass, int &rows) {
    FILE *in = fopen(name, "r");
    int nh, ns;
    if (!in || fscanf(in, "%d %d %d %d %lld", &K, &U, &nh, &ns, &W) != 5 || U != 20 || K < 17 ||
        (K > 23 && K != 25) || nh < 1 || nh > 10 * K || ns < 1 || ns > 10 * K ||
        W != (1 << (K == 20 ? 25 : 24)))
        return false;
    if (K >= 20 && (nh != 7 * K || ns != 4 * K)) return false;
    vector<int> heights(nh);
    for (int &v : heights)
        if (fscanf(in, "%d", &v) != 1) return false;
    pieceEnd.resize(ns + 1);
    for (int &v : pieceEnd)
        if (fscanf(in, "%d", &v) != 1) return false;
    for (int m : pieceEnd)
        if (m < 0 || m > 10 * K) return false;
    if (pieceEnd[0] != 0 || 2 * pieceEnd[ns] != K * U) return false;
    for (int i = 0; i < ns; i++)
        if (pieceEnd[i] >= pieceEnd[i + 1]) return false;
    for (int i = 0; i < nh; i++)
        if (heights[i] <= 0 || heights[i] > 10 * K || (i && heights[i] <= heights[i - 1])) return false;
    for (int v : pieceEnd) endAt.push_back((Int)((Big)v * ONE / U));
    for (int v : heights) lines.push_back({v, (Int)((Big)v * ONE / U), {}});
    if (fscanf(in, "%d", &rows) != 1 || rows < 1 || rows > 200000) return false;
    mass = 0;
    for (int i = 0; i < rows; i++) {
        int line, piece, f[14];
        Int w;
        if (fscanf(in, "%d %d %lld", &line, &piece, &w) != 3) return false;
        for (int &v : f)
            if (fscanf(in, "%d", &v) != 1 || v < -256 || v > 256) return false; // |f| <= 2
        if (line < 0 || line >= nh || piece < 0 || piece >= ns || w <= 0 || w > 8 * W) return false;
        mass += (Big)8 * w * (pieceEnd[piece + 1] - pieceEnd[piece]); // in units W/U
        Shift s;
        s.first = s.last = 0;
        s.zero = true;
        memset(s.F, 0, sizeof s.F);
        memset(s.G, 0, sizeof s.G);
        s.weight.assign(ns, 0);
        for (int q = 0; q < 14; q++) {
            const int i = q % 7 + 1;
            s.F[q / 7][i] = f[q];
            s.G[q / 7][i] = f[q] * (ONE / 128) >> LOG_A[i];
            if (f[q]) s.zero = false;
        }
        Shift *at = nullptr;
        for (Shift &o : lines[line].shifts)
            if (!memcmp(o.F, s.F, sizeof s.F)) at = &o;
        if (!at) {
            lines[line].shifts.push_back(s);
            at = &lines[line].shifts.back();
        }
        at->weight[piece] += w;
    }
    if (fscanf(in, "%d %lld %lld", &n, &tn, &td) != 3 || tn <= 0 || td <= 0 ||
        mass >= (Big)(K == 20 ? 512 : 1024) * W * U)
        return false;
    if (K == 20 && (rows != 32089 || mass != 262178325320LL)) return false;
    fclose(in);
    for (Line &l : lines)
        for (Shift &s : l.shifts) { // write the weight as a sum of constants on intervals
            vector<Int> w = s.weight;
            for (;;) {
                int j = 0;
                while (j < ns && !w[j]) j++;
                if (j == ns) break;
                int e = j;
                Int m = w[j];
                while (e < ns && w[e]) m = min(m, w[e++]);
                if (m > 8 * W) return false;
                s.pieces.push_back({endAt[j], endAt[e], m});
                for (int q = j; q < e; q++) w[q] -= m;
            }
            s.first = s.pieces[0].from;
            s.last = s.first;
            for (const Piece &c : s.pieces) {
                s.first = min(s.first, c.from);
                s.last = max(s.last, c.to);
            }
        }
    return true;
}

// ---------------------------------------------------------------- starting boxes (Sections 4 and 5)
static Int slope20(double t) {
    return (Int)llround(t * 1048576) * (ONE >> 20);
}
// A line a + b t below R on [t0,t1]. R is concave, so the ends decide.
static bool wall(Int t0, Int t1, Int &a, Int &b) {
    const Big r0 = t0 ? Rlow(t0) : ONE / 2, r1 = Rlow(t1);
    b = (Int)divLow((r1 - r0) * ONE, t1 - t0) - 1;
    a = t0 ? (Int)(r0 - divUp((Big)b * t0, ONE)) - 2 : ONE / 2;
    return a + divUp((Big)b * t0, ONE) <= r0 && a + divUp((Big)b * t1, ONE) <= r1;
}
static bool makeStart() {
    const Int tau = ONE / 128, middle = (Int)K * ONE / 2;
    vector<Int> t;
    for (double s = 1. / 128; s < 1 - 1e-12; s *= 1.12) t.push_back(slope20(s));
    const Int marks[4] = {ONE / 8, ONE / 4, ONE / 2, ONE};
    for (Int m : marks) t.push_back(m);
    sort(t.begin(), t.end());
    vector<Int> cut;
    for (Int s : t) {
        const bool m = find(marks, marks + 4, s) != marks + 4;
        if (cut.empty() || (s - cut.back()) * 50 > s || m) {
            if (!cut.empty() && m && (s - cut.back()) * 50 < s)
                cut.back() = s;
            else
                cut.push_back(s);
        }
    }
    if (cut[0] != tau || cut.back() != ONE) return false;
    // The first three tables came with a finer initial slope partition.
    if (K <= 19) {
        vector<Int> fine;
        for (size_t i = 0; i + 1 < cut.size(); ++i) {
            fine.push_back(cut[i]);
            if (cut[i + 1] > ONE / 16) fine.push_back((cut[i] + cut[i + 1]) / 2);
        }
        fine.push_back(ONE);
        cut.swap(fine);
    }
    for (size_t i = 0; i + 1 < cut.size(); i++) { // slopes from 1/128 to 1
        Int a, b;
        if (cut[i + 1] <= cut[i] || !wall(cut[i], cut[i + 1], a, b)) return false;
        chart.push_back({a, b, middle, 0, false, 0});
        const int c = chart.size() - 1;
        for (Int u = 0; u < 8; u++)
            for (Int v = 0; v < 8; v++)
                start.push_back({c, c, u * (ONE / 8), (u + 1) * (ONE / 8), v * (ONE / 8),
                                 (v + 1) * (ONE / 8), cut[i], cut[i + 1]});
    }
    vector<int> crit = {U / 2, K * U / 2}; // critical numbers
    auto add = [&](int v) {
        for (int s : {-1, 1})
            for (int c : {v + s * U / 2, K * U - v - s * U / 2})
                if (2 * c >= U && 2 * c <= K * U) crit.push_back(c);
    };
    for (const Line &l : lines) add(l.number);
    for (int v : pieceEnd) add(v);
    sort(crit.begin(), crit.end());
    crit.erase(unique(crit.begin(), crit.end()), crit.end());
    vector<Int> small = {0, ONE / 4096};
    for (int i = 1; i <= 20; i++)
        small.push_back(i == 20 ? tau
                                : slope20(exp(log(1. / 4096) + (log(1. / 128) - log(1. / 4096)) * i / 20)));
    for (size_t i = 0; i + 1 < small.size(); i++)
        if (small[i] >= small[i + 1]) return false;
    for (size_t q = 0; q < small.size();
         q++) { // next to the wall in short ranges of slopes, elsewhere (0,1/128] in one piece
        const bool whole = q + 1 == small.size();
        const Int t0 = whole ? 0 : small[q], t1 = whole ? tau : small[q + 1];
        Int a, b;
        if (!wall(t0, t1, a, b)) return false;
        const int first = chart.size();
        for (size_t i = 0; i < crit.size(); i++) {
            const Int c = (Int)((Big)crit[i] * ONE / U);
            const bool w = 2 * crit[i] == U;
            chart.push_back(
                {w ? a : c, w ? b : -2 * ONE, c, 2 * crit[i] == K * U ? 0 : 2 * ONE, true, crit[i]});
            if (i + 1 < crit.size()) {
                const Int d = (Int)((Big)crit[i + 1] * ONE / U);
                if (d - c < 4 * tau) return false;
                chart.push_back({c, 2 * ONE, d, -2 * ONE, false, 0});
            }
        }
        const int last = chart.size();
        for (int p = first; p < last; p++)
            for (int r = first; r < last; r++)
                if ((p == first || r == first) != whole) start.push_back({p, r, 0, ONE, 0, ONE, t0, t1});
    }
    return true;
}

// For every terminal box, evaluate the line bound. Keep the maximum
// deficit for each outward-rounded rectangle and slope range.

// Some leaves can be too coarse for the final line weights. Subdivide
// them further if necessary. Scores only choose a splitting direction.
// Each successful split must certify BOTH halves by the same rules.
static thread_local size_t calls, withPoint, subdivisions;
using Weights = array<Int, 27 * 27>;
static thread_local Weights prior;    // split heuristic, reset for each root
static thread_local Weights required; // maxima on the half-grid (sides 20–22)

static int choose(const Box &b) {
    const Int t = b.t1, dt = t - b.t0;
    const auto score = [t](const Chart &c) -> Int {
        if (c.near) return 35;
        return max<Int>(1, (100 * ((c.a1 - c.a0) + Int(unit(Big(c.b1 - c.b0) * t)))) / ONE);
    };
    Int x = (b.x1 - b.x0) * score(chart[b.cx]);
    Int y = (b.y1 - b.y0) * score(chart[b.cy]);
    Int s = dt * (t <= ONE / 128 ? 30 : min<Int>(2400, max<Int>(100, 22 * ONE / t)));
    if (!b.t0 && t <= ONE / 32768) s = 0;
    if (b.t0 && 155 * b.t0 < 100 * t) s = min<Int>(15 * ONE, Int(Big(30) * dt * ONE / (100 * b.t0)));
    if (b.x1 - b.x0 < 8192) x = 0;
    if (b.y1 - b.y0 < 8192) y = 0;
    if (dt < 8192) s = 0;
    return x >= y && x >= s ? 0 : y >= s ? 1 : 2;
}

static bool checkLeaf(const Box &b, int depth) {
    int site;
    const Int z = value(b, site);
    if (z >= need) return true;
    bool valid = site >= 0 && z > need - creditUnit / 100;
    if (K < 19 && depth < 49) {
        const Int epsilon = depth >= 44   ? creditUnit / 90000
                            : depth >= 38 ? creditUnit / 200000
                            : depth >= 33 ? creditUnit / 400000
                                          : 0;
        if (!valid || need - z > max(epsilon, prior[site])) {
            Box p, q;
            if (halve(b, choose(b), p, q)) {
                ++subdivisions;
                return checkLeaf(p, depth + 1) && checkLeaf(q, depth + 1);
            }
        }
    }
    if (!valid) return false;
    const Int deficit = need - z;
    ++withPoint;
    if (!finePoints()) {
        required[site] = max(required[site], deficit);
        return true;
    }
    // A large known demand near the same point makes further bisection
    // less useful. This heuristic never supplies any credit.
    prior[site] = max(prior[site], deficit);
    Int &w = requests[hull];
    w = max(w, deficit);
    return true;
}

// Every root is a preorder tree. Marks 0, 1 and 2 split x, y or slope.
// A 3 terminates a branch. Only zero padding in the final byte is allowed.
static bool readForest(const char *name, int count, vector<unsigned char> &seq, vector<size_t> &offset) {
    FILE *f = fopen(name, "rb");
    if (!f) return false;
    size_t first = seq.size();
    for (int c; (c = fgetc(f)) != EOF;)
        for (int i = 0; i < 4; i++) seq.push_back((c >> (2 * i)) & 3);
    const bool ok = !ferror(f);
    if (fclose(f) || !ok) return false;
    size_t at = first;
    for (int i = 0; i < count; i++) {
        offset.push_back(at);
        int pending = 1;
        while (pending) {
            if (at >= seq.size() || pending > 150) return false;
            pending += seq[at++] == 3 ? -1 : 1;
        }
    }
    if (seq.size() - at > 3) return false;
    while (seq.size() > at) {
        if (seq.back() != 0) return false;
        seq.pop_back();
    }
    return true;
}

// Replay one tree in the same order as its stored marks, visiting both children.
// The depth here also governs optional refinements at sides 17 and 18.
static bool replayRoot(const Box &root, const unsigned char *pos, const unsigned char *end) {
    calls = withPoint = subdivisions = 0;
    prior.fill(0);
    vector<pair<Box, int>> stack = {{root, 0}};
    while (!stack.empty()) {
        auto [box, depth] = stack.back();
        stack.pop_back();
        if (pos == end) return false;
        int mark = *pos++;
        if (mark == 3) {
            ++calls;
            if (!checkLeaf(box, depth)) return false;
        } else {
            Box a, b;
            if (!halve(box, mark, a, b)) return false;
            stack.push_back({b, depth + 1});
            stack.push_back({a, depth + 1});
        }
    }
    return pos == end;
}

int main(int argc, char **argv) {
    if (argc != 5) {
        fprintf(stderr, "usage: verify table large small threads\n");
        return 1;
    }
    int n, rows;
    Int tn, td, W;
    Big mass;
    if (!readTable(argv[1], n, tn, td, W, mass, rows) || n != K * K - 9 || tn < 990000000 ||
        tn > 1000000000 || td != 1000000000)
        return 2;
    need = Int(divUp(Big(W) * tn, td)) << 26;
    creditUnit = W << 26;
    const int edge2 = (K == 22 || K == 23) ? 19 : 0;
    corner = edge2 * (ONE / 2);
    if (!makeStart()) return 3;
    int split = 0;
    while (split < (int)start.size() && start[split].t0 >= ONE / 128) ++split;
    if (split != (K <= 19 ? 4736 : 2944) || split >= (int)start.size()) return 3;
    int threads = atoi(argv[4]);
    if (threads < 1 || threads > 256) return 3;
    vector<unsigned char> seq;
    vector<size_t> offset;
    if (!readForest(argv[2], split, seq, offset) || !readForest(argv[3], start.size() - split, seq, offset))
        return 4;
    offset.push_back(seq.size());
    const size_t roots = start.size();
    const size_t leaves = (roots + seq.size()) / 2;
    printf("case %d %d %lld %lld %lld %lld %zu %zu %d\n", K, rows, Int(mass), U * W, need, creditUnit,
           roots, leaves, edge2);
    fflush(stdout);

    const auto t0 = chrono::steady_clock::now();
    atomic<size_t> next(0), done(0), tested(0), extra(0), points(0);
    atomic<bool> failed(false);
    vector<thread> workers;
    vector<Demands> demands(threads);
    vector<Weights> weights(threads);
    for (int i = 0; i < threads; ++i)
        workers.emplace_back([&, i] {
            while (!failed) {
                const size_t q = next++;
                if (q >= roots) break;
                if (!replayRoot(start[q], seq.data() + offset[q], seq.data() + offset[q + 1])) {
                    fprintf(stderr, "k=%d failed at root %zu\n", K, q);
                    failed = true;
                    break;
                }
                tested += calls;
                extra += subdivisions;
                points += withPoint;
                const size_t d = ++done;
                if (d == 10 || (d <= size_t(split) ? d % 100 == 0 : d % 10000 == 0) || d == roots) {
                    double elapsed = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
                    fprintf(stderr, "k=%d  %zu/%zu roots, %zu/%zu stored leaves, %.1f s\n", K, d, roots,
                            size_t(tested), leaves, elapsed);
                }
            }
            demands[i].swap(requests);
            weights[i] = required;
        });
    for (auto &worker : workers) worker.join();
    if (failed || done != roots || 2 * tested != roots + seq.size()) return 5;

    // Combine workers by maximum, since each record concerns a single possible tile.
    Demands total;
    for (const auto &part : demands)
        for (const auto &[rect, w] : part) total[rect] = max(total[rect], w);
    for (const auto &[r, w] : total)
        printf("rect %d %d %d %d %d %d %lld\n", r[0], r[1], r[2], r[3], r[4], r[5], w);
    size_t sites = 0;
    for (int j = 0; j < 27 * 27; ++j) {
        Int weight = 0;
        for (const auto &part : weights) weight = max(weight, part[j]);
        if (weight) {
            printf("point %d %d %lld\n", j / 27, j % 27, weight);
            ++sites;
        }
    }
    // No local result proves a side until the Python driver checks every
    // deficit, the inherited measure and the final strict mass inequality.
    printf("end %zu %zu %zu %zu %zu %zu\n", size_t(done), size_t(tested), size_t(extra), size_t(points),
           total.size(), sites);
    return fflush(stdout) || ferror(stdout) ? 6 : 0;
}
