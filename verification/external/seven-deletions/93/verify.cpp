// Geometric checker for seven deletions with integrated direction selectors. Adapted from the
// refit.cpp of Joost de Winter under MIT, and the earlier seven-deletion checker. Side 399/40.
// Every box must meet the same target, including arbitrarily small positive tilts. The contact
// lemma in the paper handles aligned tiles.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>

#include <string>
#include <vector>
using namespace std;
using I = int64_t;
using W = __int128_t;
constexpr I G = 997920000, H = G / 2, M = G * G, D = 1 << 24;
constexpr I REC = 1 << 30;
constexpr int NR = 3, NX = 198, SHIFTED = 124, MAX = NX + 2 * SHIFTED;
constexpr I STEP = G / 4096;
static int bucket[41000];
static I mesh, full, cut1, threshold, K, allrows, height[MAX + 1];
static int cnt;
static I ray[NR + 1]; // 1=m_0<...<m_(cnt-1)
static vector<I> boundaries;
static vector<int> here[MAX + 1];
struct Aff {
    // Rounded bounds for intercept and slope of each angular shift.
    I ahi, bhi, alo, blo;
};
struct Selector {
    I a[NR], b[NR];
    Aff hor[NR], ver[NR];
};
static Selector sel[MAX + 1];
static I pos[MAX + 1], edge;
static vector<I> cuts;

struct Line {
    I l, r, w;
};
struct Axis {
    I q, z;
}; // value (q+z*t)/G
struct Band {
    Axis a, b;
};
struct Box {
    Band x, y;
    I a, b;
    int depth;
};
struct Atom {
    W v[8];
};
static vector<Line> lines[MAX + 1];
static I val[MAX + 1][NX + 1];
static W prefix[MAX + 1][NX + 1]; // exact masses (ticks of length times density multiplier)
static vector<Line> byEnd[MAX + 1];
static int qa[MAX + 1][NX + 2], qb[MAX + 1][NX + 2];

// For 0 <= x < edge return j with pos[j] <= x < pos[j+1].
static inline int cell(I x) {
    int i = bucket[x / STEP];
    while (pos[i + 1] <= x)
        ++i;
    return i;
}

static I fdiv(W n, I d) {
    assert(d > 0);
    return I(n < 0 ? -((-n + d - 1) / d) : n / d);
}
static I fsmall(I n, I d) {
    if (d == 2)
        return n < 0 ? -((-n + 1) / 2) : n / 2;
    return n < 0 ? -((-n + d - 1) / d) : n / d;
}
static I cdiv(W n, I d) {
    return -fdiv(-n, d);
}
static I sqroot(I n) {
    I l = G, h = 2 * G;
    while (h - l > 1) {
        I m = (l + h) / 2;
        if (m * m <= n)
            l = m;
        else
            h = m;
    }
    assert(l * l <= n && (l + 1) * (l + 1) > n);
    return l;
}
static I down(I n) {
    return n >= 0 ? n / D : -((-n + D - 1) / D);
}
static I low(Axis x, I t) {
    return x.q + down(x.z * t);
}
static I high(Axis x, I t) {
    return x.q - down(-x.z * t);
}
static Axis neg(Axis x) {
    return {-x.q, -x.z};
}
// Endpoints of the tilt t=tan(theta), in units 1/D. Output lengths use 1/G.
// s, w, f, r round down, R rounds up. f is the tangent under 1/t.
struct Params {
    I t[2], s[2], w[2], f[2], r[2], R[2], delta;
    int zone;
    I plus[NR][2], minus[NR][2], diag[2];
    Params(I a, I b) : t{a, b}, delta(b - a) {
        for (int i = 0; i < 2; ++i) {
            I j = t[i];
            s[i] = sqroot(M + I(W(M) * j * j / (D * D)));
            w[i] = I(W(G) * G * j / (2 * D * (G + s[i] + 1)));
            f[i] = a == 0 ? I((W(2 * b - j) * REC * D) / (b * b))
                          : I((W(4) * REC * D * t[1 - i]) / ((a + b) * (a + b)));
            r[i] = I((W(G) * G * (D + j)) / (2 * D * (s[i] + 1)));
            R[i] = cdiv(W(G) * G * (D + j), 2 * D * s[i]);
        }
    }
    void support() {
        zone = cnt - 1;
        while (zone > 0 && t[1] * ray[zone] > D)
            zone--;
        assert(t[1] * ray[zone] <= D && (zone == cnt - 1 || t[0] * ray[zone + 1] >= D));
        const I loss = t[1] <= D / 2 ? 0 : cdiv(W(G) * delta * delta, 8 * D * D);
        for (int i = 0; i < 2; i++) {
            I j = t[i];
            diag[i] = M / (s[i] + 1) - loss;
            for (int l = 1; l < cnt; l++) {
                I m = ray[l];
                // (m,-1), (1,m) have the same support. Their oppositely
                // sloped partners have the other support. Concave by sector.
                plus[l][i] = I(W(M) * ((m + 1) * D + (m - 1) * j) / (2 * D * (s[i] + 1)));
                minus[l][i] = I(W(M) * (m * D + j + abs(D - m * j)) / (2 * D * (s[i] + 1)));
            }
        }
    }
};
// Affine lower bound for the signed right endpoint relative to the center.
// At either tilt endpoint i, take the smaller of the two lower affine cut values.
static inline I right(const Params &p, Axis y, I h, int i, I ah, I bh, I av, I bv, I loss) {
    const I t = p.t[i], z = H + h - y.q + av;
    const I A = p.s[i] / 2 + down((low(y, t) - h - bh) * t) - ah - loss;
    assert(z >= 0 || p.t[0] > 0);
    const I B = p.w[i] - y.z + bv + (z >= 0 ? I(W(z) * p.f[i] / REC) : fsmall(z * D, t));
    return min(A, B);
}
// Entries are scaled by G times the mass threshold. One signed term per subset, counted at
// all eight vertices or dropped at all eight. Dropping nonnegative true mass is safe.
struct Sums {
    W total[8] = {};
    vector<Atom> maybe;
    void put(const Atom &a) {
        bool positive = false, neg = false;
        for (int k = 0; k < 8; k++) {
            positive |= a.v[k] > 0;
            neg |= a.v[k] < 0;
        }
        if (!neg) {
            for (int k = 0; k < 8; k++)
                total[k] += a.v[k];
        } else if (positive)
            maybe.push_back(a);
    }
    W lower(W target) {
        W m = *min_element(total, total + 8);
        while (m < target && !maybe.empty()) {
            int worst = min_element(total, total + 8) - total;
            int at = -1;
            for (int j = 0; j < int(maybe.size()); j++) {
                auto &e = maybe[j];
                if (total[worst] + e.v[worst] <= m)
                    continue;
                W a = total[0] + e.v[0];
                for (int l = 1; l < 8; l++)
                    a = min(a, total[l] + e.v[l]);
                if (a > m) {
                    m = a;
                    at = j;
                }
            }
            if (at < 0)
                break;
            for (int k = 0; k < 8; k++)
                total[k] += maybe[at].v[k];
            maybe[at] = maybe.back();
            maybe.pop_back();
        }
        return m;
    }
};
struct Range {
    Axis a[2];
    I lo, hi, loss[2][2];
    Range(Band b, const Params &p) : a{b.a, b.b} {
        for (int k = 0; k < 2; k++)
            for (int d = 0; d < 2; d++)
                loss[k][d] = cdiv(W(max<I>((d ? -1 : 1) * a[k].z + G / 4, 0)) * p.delta * p.delta,
                                  4 * D * D);
        lo = min(low(b.a, p.t[0]), low(b.a, p.t[1]));
        hi = max(high(b.b, p.t[0]), high(b.b, p.t[1]));
    }
};
// u is a lower estimate of the upper endpoint and v an upper estimate of
// the lower endpoint. Preserve reversed chords as signed terms.
struct Chord {
    I u[8], v[8], umax, vmin;
    bool build(const Params &p, const Range &x, const Range &y, I h, bool vert,
               const Selector *shift) {
        if (!p.t[0] && (max(y.a[0].q, y.a[1].q) > h + H || min(y.a[0].q, y.a[1].q) < h - H))
            return false;
        umax = -G * 100;
        vmin = G * 100;
        bool any = false;
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < 2; j++) {
                Axis Y = y.a[j];
                I a, b;
                if (!shift) {
                    a = right(p, Y, h, i, 0, 0, 0, 0, y.loss[j][0]);
                    b = right(p, neg(Y), -h, i, 0, 0, 0, 0, y.loss[j][1]);
                } else {
                    const I t = p.t[i], R0 = t ? p.r[i] : H, vl = low(Y, t) - h,
                            vu = high(Y, t) - h;
                    if (max(vu, -vl) > R0) {
                        I n = abs((Y.q - h) * D + Y.z * t);
                        if (W(n) * (2 * D * D + t * t) > W(G) * (D + t) * D * D)
                            return false;
                    }
                    const Aff &hor = shift->hor[p.zone], &ver = shift->ver[p.zone];
                    a = right(p, Y, h, i, hor.ahi, hor.bhi, ver.alo, ver.blo, y.loss[j][0]);
                    b = right(p, neg(Y), -h, i, -hor.alo, -hor.blo, -ver.ahi, -ver.bhi,
                              y.loss[j][1]);
                    const I diag = p.diag[i] - max(vu - shift->a[0], shift->a[0] - vl);
                    a = min({a, diag, R0});
                    b = min({b, diag, R0});
                    for (int l = 1; l < cnt; l++) {
                        I m = ray[l], P = p.minus[l][i], N = p.plus[l][i];
                        I A = shift->a[l], B = shift->b[l];
                        // Horizontal support cuts for n=(m,1),(m,-1),(1,m),(1,-m).
                        a = min({a, fsmall(min(P + vl - A, N - vu + A), m), N + m * vl - B,
                                 P - m * vu + B});
                        b = min({b, fsmall(min(P - vu + A, N + vl - A), m), N - m * vu + B,
                                 P + m * vl - B});
                    }
                }
                if (vert)
                    swap(a, b);
                for (int k = 0; k < 2; k++) {
                    int m = i * 4 + (vert ? 2 * j + k : 2 * k + j);
                    u[m] = low(x.a[k], p.t[i]) + a;
                    v[m] = high(x.a[k], p.t[i]) - b;
                    umax = max(umax, u[m]);
                    vmin = min(vmin, v[m]);
                    any |= u[m] > v[m];
                }
            }
        return any;
    }
};
static void scan(Sums &sum, const Params &p, const Range &x, const Range &y, bool vert) {
    int lo = lower_bound(pos, pos + full + 1, y.lo - p.R[1]) - pos;
    int hi = upper_bound(pos, pos + full + 1, y.hi + p.R[1]) - pos - 1;
    for (int row = lo; row <= hi; row++)
        for (int h : here[row]) {
            Chord c{};
            if (!c.build(p, x, y, pos[row], vert, h > full ? &sel[h] : nullptr))
                continue;
            auto piece = [&](const Line &r) {
                Atom a;
                for (int k = 0; k < 8; k++) {
                    I z = min(r.r, c.u[k]) - max(r.l, c.v[k]);
                    a.v[k] = W(z) * r.w;
                }
                sum.put(a);
            };
            const I U = *min_element(c.u, c.u + 8), V = *max_element(c.v, c.v + 8);
            if (U > V && c.vmin > 0 && c.umax < edge) {
                // The interval [V,U] is shared by the eight signed chords.
                // Integrate it, then extend to either side using the minimum
                // density encountered so far. Step increases are optional
                // signed pieces, starting strictly beyond the shared part.
                const int i = cell(U), j = cell(V - 1);
                W common = (prefix[h][i] - prefix[h][j]) + W(U - pos[i]) * val[h][i] -
                           W(V - pos[j]) * val[h][j];
                for (int k = 0; k < 8; k++)
                    sum.total[k] += common;
                for (I a = U, w = val[h][i], l = i; a < c.umax; l++) {
                    w = min(w, val[h][l]);
                    if (!w)
                        break;
                    I b = pos[l + 1];
                    for (int k = 0; k < 8; k++)
                        sum.total[k] += W(w) * max<I>(0, min(b, c.u[k]) - a);
                    a = b;
                }
                for (I b = V, w = val[h][j], l = j; b > c.vmin; l--) {
                    w = min(w, val[h][l]);
                    if (!w)
                        break;
                    I a = pos[l];
                    for (int k = 0; k < 8; k++)
                        sum.total[k] += W(w) * max<I>(0, b - max(a, c.v[k]));
                    b = a;
                }
                // Only pieces strictly outside the core, excluding a piece
                // that starts at U or ends at V (already included above).
                for (int l = qa[h][i + 1]; l < int(lines[h].size()) && lines[h][l].l < c.umax; l++)
                    piece(lines[h][l]);
                for (int l = qb[h][j + 1] - 1; l >= 0 && byEnd[h][l].r > c.vmin; l--)
                    piece(byEnd[h][l]);
            } else {
                for (const auto &z : lines[h]) {
                    if (z.l >= c.umax)
                        break;
                    if (z.r > c.vmin)
                        piece(z);
                }
            }
        }
}
static thread_local I nodes;
static I check(const Box &b, I T, int &maxd, Params &p) {
    nodes++;
    maxd = max(maxd, b.depth);
    Range x(b.x, p), y(b.y, p);
    for (Band u : {b.x, b.y})
        for (I t : {b.a, b.b})
            assert((u.b.q - u.a.q) * D + (u.b.z - u.a.z) * t >= 0);
    if (x.hi < p.r[0] || y.hi < p.r[0])
        return T;
    p.support();
    Sums sums;
    scan(sums, p, x, y, false);
    scan(sums, p, y, x, true);
    W m = sums.lower(W(T) * G);
    assert(m >= 0 && m < W(1000) * M);
    return I(m / G);
}
static I width(Band b) {
    return b.b.q - b.a.q + abs(b.b.z - b.a.z) / 8;
}
static bool prove(Box b, I T, int &md) {
    Params p(b.a, b.b);
    if (b.b <= D / 8) {
        const auto &par = p;
        I s = par.s[1] + 1;
        I cut = I(W(G) * G * (G + s - cdiv(b.b * G, D)) / (2 * s * (G + s)));
        for (Band *r : {&b.x, &b.y}) {
            if (r->a.q == H && r->a.z < cut) {
                auto margin = [&](I t) { return (r->b.q - H) * D + (r->b.z - cut) * t; };
                if (max(margin(b.a), margin(b.b)) < 0)
                    return true;
                if (min(margin(b.a), margin(b.b)) >= 0)
                    r->a.z = cut;
            }
            if (r->a.q == r->b.q && r->a.z > r->b.z)
                return true;
        }
    } else {
        for (Band *r : {&b.x, &b.y}) {
            if (!r->a.z && !r->b.z) {
                r->a.q = max(r->a.q, p.r[0]);
                if (r->a.q > r->b.q)
                    return true;
            }
        }
    }
    if (check(b, T, md, p) >= T)
        return true;
    // An unresolved leaf rejects the certificate. There are no disk repairs.
    if (b.depth >= 65 || nodes > 2400000 || b.b - b.a <= 1)
        return false;
    Box c = b;
    b.depth++;
    c.depth++;
    auto size = [&](Band v) {
        I d = v.b.z - v.a.z;
        return (v.b.q - v.a.q) + d * (d > 0 ? b.b : b.a) / D;
    };
    I wx = b.a >= cut1 ? size(b.x) : width(b.x), wy = b.a >= cut1 ? size(b.y) : width(b.y);
    I wt = (b.b - b.a) * G / D;
    if (b.a >= D / 64)
        wt += wt / 2;
    if (wt >= max(wx, wy)) {
        c.a = b.b = (b.a + b.b) / 2;
    } else {
        Band &a = wx > wy ? b.x : b.y, &z = wx > wy ? c.x : c.y;
        Axis mid = {(a.a.q + a.b.q) / 2, (a.a.z + a.b.z) / 2};
        a.b = z.a = mid;
    }
    return prove(b, T, md) && prove(c, T, md);
}
static vector<Band> bands(int i, bool small) {
    I x = cuts[i], y = cuts[i + 1];
    if (!small)
        return {{{x, 0}, {y, 0}}};
    I v = H;
    return {{{x, 0}, {x, v}}, {{x, v}, {y, -v}}, {{y, -v}, {y, 0}}};
}
static bool root(int x, int y, int k, I T, int &md) {
    const auto &t = boundaries;
    if (k <= 1) {
        Band X{{cuts[x], 0}, {cuts[x + 1], 0}}, Y{{cuts[y], 0}, {cuts[y + 1], 0}};
        Box box{X, Y, t[k], t[k + 1], 0};
        Params params(box.a, box.b);
        if (check(box, T, md, params) >= T)
            return true;
    }
    // The second band is a union of dyadic intervals [a,2a].
    // On each one use moving cuts only if they fit the entire band.
    if (k == 1) {
        for (I a = cut1; a < D / 8; a *= 2) {
            I b = 2 * a;
            Band X0{{cuts[x], 0}, {cuts[x + 1], 0}}, Y0{{cuts[y], 0}, {cuts[y + 1], 0}};
            Box box{X0, Y0, a, b, 0};
            Params params(a, b);
            if (check(box, T, md, params) >= T)
                continue;
            auto pieces = [&](int j) -> vector<Band> {
                I l = cuts[j], u = cuts[j + 1], w = u - l;
                if (w * D <= a * G)
                    return {{{l, 0}, {u, 0}}};
                I v = min(H, (w * D - 1) / (4 * a));
                return {{{l, 0}, {l, v}}, {{l, v}, {u, -v}}, {{u, -v}, {u, 0}}};
            };
            for (auto X : pieces(x))
                for (auto Y : pieces(y))
                    if (!prove({X, Y, a, b, 0}, T, md))
                        return false;
        }
        return true;
    }
    for (auto X : bands(x, k == 0))
        for (auto Y : bands(y, k == 0)) {
            if (!prove({X, Y, t[k], t[k + 1], 0}, T, md))
                return false;
        }
    return true;
}
// Factor a row into overlapping constant segments with nonnegative weights.
static void add(int i, int a, int b, I base) {
    if (a >= b)
        return;
    int j = int(min_element(val[i] + a, val[i] + b) - val[i]);
    I v = val[i][j];
    if (v > base)
        lines[i].push_back({pos[a], pos[b], (v - base)});
    add(i, a, j, v);
    add(i, j + 1, b, v);
}

static void load(const char *file) {
    ifstream f(file);
    assert(f >> K >> mesh >> full >> edge >> threshold);
    assert(K == 10 && mesh == 20 && full == NX && edge == 399 * (G / 40));
    assert(threshold > 0 && threshold <= G && edge % 2 == 0 && (K - 1) * G < edge && edge <= K * G);
    const int c = full / 2, m = 2 * c;
    for (int i = 0; i <= m; i++) {
        assert(f >> pos[i]);
        assert(0 <= pos[i] && pos[i] <= edge);
        if (i)
            assert(pos[i] > pos[i - 1]);
        if (i >= c)
            assert(pos[i] + pos[m - i] == edge);
        for (I p : {pos[i] + H, pos[i] - H})
            if (p >= H && p <= edge / 2)
                cuts.push_back(p);
    }
    assert(pos[0] == 0 && pos[m] == edge);
    assert(edge / STEP < 41000);
    for (I i = 0; i * STEP < edge; i++)
        bucket[i] = upper_bound(pos, pos + m + 1, i * STEP) - pos - 1;
    cuts.push_back(edge / 2);
    sort(cuts.begin(), cuts.end());
    cuts.erase(unique(cuts.begin(), cuts.end()), cuts.end());
    assert(cuts.front() == H && cuts.back() == edge / 2);
    cut1 = D / 32;
    for (int i = 1; i < int(cuts.size()); i++)
        while ((cuts[i] - cuts[i - 1]) * D <= cut1 * G) {
            cut1 /= 2;
            assert(cut1 > 1);
        }
    for (int i = 1; i <= c; i++)
        for (int j = 0; j < c; j++) {
            I v;
            assert(f >> v);
            assert(v >= 0 && v <= 100 * G);
            val[i][j] = val[m - i][j] = val[i][m - 1 - j] = val[m - i][m - 1 - j] = v;
        }
    allrows = m;
    for (int i = 0; i <= m; i++)
        height[i] = i;
    assert(f >> cnt && 1 <= cnt && cnt <= NR);

    for (int l = 0; l < cnt; l++) {
        assert(f >> ray[l]);
        assert((!l ? ray[l] == 1 : ray[l] > ray[l - 1]) && ray[l] <= 64);
        assert(D % ray[l] == 0);
    }

    assert(cnt == 3 && ray[0] == 1 && ray[1] == 2 && ray[2] == 8);
    boundaries = {0, cut1, D / 8, D / 4, D / 2, D};
    for (int l = 0; l < cnt; l++)
        boundaries.push_back(D / ray[l]);
    sort(boundaries.begin(), boundaries.end());
    boundaries.erase(unique(boundaries.begin(), boundaries.end()), boundaries.end());
    assert(cut1 == D / 128 && boundaries.size() == 6);
    int count;
    assert(f >> count && count == SHIFTED);
    for (int index = 0; index < count; index++) {
        I u;
        assert(f >> u && u >= 1 && u <= c);
        int lo = ++allrows, hi = ++allrows;
        height[lo] = u;
        height[hi] = m - u;
        for (int l = 0; l < cnt; l++) {
            I a, b;
            assert(f >> a >> b);
            assert(-G <= a && a <= G && -G <= b && b <= G && (l > 0 || a == b));
            sel[lo].a[l] = a;
            sel[lo].b[l] = b;
            sel[hi].a[l] = -a;
            sel[hi].b[l] = -b;
        }
        // In the sector [1/n,1/m] interpolate f(1,t) or f(-t,1)
        // linearly between v[n]/n and v[m]/m. The final sector meets t=0.
        for (int j : {lo, hi})
            for (int l = 0; l < cnt; l++) {
                auto fit = [&](I *q) -> Aff {
                    if (l + 1 == cnt)
                        return {0, q[l], 0, q[l]};
                    I lowerRay = ray[l], upperRay = ray[l + 1];
                    I a = q[l + 1] - q[l], b = upperRay * q[l] - lowerRay * q[l + 1];
                    return {cdiv(a, upperRay - lowerRay), cdiv(b, upperRay - lowerRay),
                            fdiv(a, upperRay - lowerRay), fdiv(b, upperRay - lowerRay)};
                };
                sel[j].hor[l] = fit(sel[j].a);
                sel[j].ver[l] = fit(sel[j].b);
            }
        for (int j = 0; j < c; j++) {
            I v;
            assert(f >> v && v >= 0 && v <= 100 * G);
            val[lo][j] = val[lo][m - 1 - j] = val[hi][j] = val[hi][m - 1 - j] = v;
        }
    }
    string extra;
    assert(!(f >> extra));
    W total = 0;
    for (int i = 0; i <= allrows; i++) {
        add(i, 0, m, 0);
        if (!lines[i].empty())
            here[height[i]].push_back(i);
        sort(lines[i].begin(), lines[i].end(), [](auto a, auto b) { return a.l < b.l; });
        byEnd[i] = lines[i];
        sort(byEnd[i].begin(), byEnd[i].end(), [](auto a, auto b) { return a.r < b.r; });
        int a = 0, b = 0;
        for (int j = 0; j <= m + 1; j++) {
            I end = j <= m ? pos[j] : edge + 1;
            while (a < int(lines[i].size()) && lines[i][a].l < end)
                ++a;
            while (b < int(byEnd[i].size()) && byEnd[i][b].r < end)
                ++b;
            qa[i][j] = a;
            qb[i][j] = b;
            if (j > 0 && j <= m)
                prefix[i][j] = prefix[i][j - 1] + W(val[i][j - 1]) * (pos[j] - pos[j - 1]);
        }
        I restored[NX] = {};
        for (auto u : lines[i]) {
            int l = lower_bound(pos, pos + m + 1, u.l) - pos;
            int h = lower_bound(pos, pos + m + 1, u.r) - pos;
            assert(h <= m && pos[l] == u.l && pos[h] == u.r);
            for (int j = l; j < h; ++j)
                restored[j] += u.w;
        }
        for (int j = 0; j < m; j++) {
            assert(restored[j] == val[i][j]);
            total += 2 * W(restored[j]) * (pos[j + 1] - pos[j]);
        }
    }
    assert(total < 1000 * W(M));
    const I massCeil = cdiv(total, G);
    cout << "integer slack " << ((K * K - 7) * threshold - massCeil) << endl;
    cout << "TABLE " << mesh << " side " << edge << " scale " << G << " cost " << massCeil << endl;
}

int main(int argc, char **argv) {
    assert(argc == 2);
    load(argv[1]);
    const int n = int(cuts.size()) - 1, bands = int(boundaries.size()) - 1;
    assert(n == 89);
    I cases = 0, work = 0, md = 0;
// Each folded center pair is checked once for each of the five bands.
#pragma omp parallel for schedule(dynamic, 9) reduction(+ : cases, work) reduction(max : md)
    for (int l = 0; l < n * n * bands; l++) {
        int a = l % (n * n) / n, b = l % n, k = bands - 1 - l / (n * n);
        int depth = 0;
        nodes = 0;
        if (!root(a, b, k, threshold, depth)) {
            cerr << "Unresolved root " << a << " " << b << " " << k << endl;
            abort();
        }
        cases++;
        md = max(md, I(depth));
        work += nodes;
    }
    assert(cases == bands * n * n);
    cout << "DONE " << n << " roots " << cases << " nodes " << work << " depth " << md << " target "
         << threshold << " loose 0" << endl;
}
