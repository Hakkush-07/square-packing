// Second implementation for the side-nine witness. See the paper for the
// shared mathematical inequalities from de Winter's interpolation method.
// The selector orbit is materialized separately, in Python. This program
// uses one slope interval per linear piece, an independent integer scale,
// and a different way to combine the signed chord contributions.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#include "../bounds.hpp"
using namespace std;
using Z = long long;
using Big = __int128_t;
constexpr Z G = 1000000000LL, H = G / 2, E = G / 20;
constexpr Z P = 40LL * 262144, T = 997500000;
constexpr Z knot[7] = {-20, -7, -2, 0, 2, 7, 20};
struct Piece {
    Z l, r, w;
};
struct Tag {
    Z x[12];
    Z w;
};
vector<Piece> grid[181];
vector<Tag> nearby[19][19];

Z floorq(Big a, Z b) {
    assert(b > 0);
    Big u = a / b - (a < 0 && a % b != 0);
    assert(-Big(1000000000000000000LL) < u && u < Big(1000000000000000000LL));
    return Z(u);
}
struct Level {
    Z t, s, span, halfangle;
    Level(Z t) : t(t) {
        Big m = Big(G) * G * (P * P + t * t);
        Z a = G, b = 2 * G;
        while (b - a > 1) {
            Z r = (a + b) / 2;
            if (Big(r) * r * P * P <= m)
                a = r;
            else
                b = r;
        }
        s = a;
        span = Z(Big(G) * G * (P + t) / (2 * P * b));
        halfangle = Z(Big(G) * G * t / (2 * P * (G + b)));
        bounds::level(P, t, s, halfangle, span);
    }
};
struct Rail {
    Z c, b;
    Z lo(Z t) const { return c + floorq(b * t, P); }
    Z hi(Z t) const { return c - floorq(-b * t, P); }
};
struct Strip {
    Rail l, r;
};
struct Rectangle {
    Strip side[2];
    Z a, b;
};
struct Bounds {
    Z l[2], r[2];
    Bounds(const Rectangle &box) {
        for (int j = 0; j < 2; j++) {
            auto z = box.side[j];
            l[j] = min(z.l.lo(box.a), z.l.lo(box.b));
            r[j] = max(z.r.hi(box.a), z.r.hi(box.b));
        }
    }
};

// Produce a horizontal right or negated-left endpoint, using signed
// normal displacement (line height minus the normal coordinate).
Z reachBound(const Level &v, Z d, Z slope, Z sec, Z tanFloor) {
    Z e = v.s / 2 + floorq(-Big(d) * v.t * P + Big(slope) * v.t * v.t, P * P);
    if (slope > -G / 4)
        e += floorq(-Big(slope + G / 4) * sec, 4 * P * P);
    Z k = H + d;
    Z g = k >= 0 ? Z(Big(k) * tanFloor / G) : floorq(k * P, v.t);
    return min(e, v.halfangle - slope + g);
}
using Cost = array<Big, 8>;
void lines(const Rectangle &box, const Bounds &h, const Level (&v)[2], Cost &total) {
    Z dt = box.b - box.a, sec = dt * dt;
    Z mid2 = box.a ? box.a + box.b : 2 * box.b;
    Z tanFloor[2];
    for (int w = 0; w < 2; w++)
        tanFloor[w] = Z(Big(4) * P * G * (mid2 - v[w].t) / (mid2 * mid2));
    for (int j = 0; j < 2; j++) {
        int t = 1 - j;
        int begin = max<Z>(0, (h.l[j] - 710000000) / E);
        int last = min<Z>(180, (h.r[j] + 710000000) / E);
        for (int row = begin; row <= last; row++) {
            if (grid[row].empty())
                continue;
            Z l = row * E;
            Strip n = box.side[j];
            if (box.a == 0 && (n.l.c < l - H || n.r.c > l + H))
                continue;
            Z left[8], right[8];
            Z high = -100 * G, low = 100 * G;
            bool nonempty = false;
            for (int i = 0; i < 2; i++)
                for (int c = 0; c < 2; c++) {
                    Rail y = c ? n.r : n.l;
                    Z d = (j ? 1 : -1) * (l - y.c), b = (j ? 1 : -1) * y.b;
                    Z L = reachBound(v[i], -d, -b, sec, tanFloor[i]);
                    Z R = reachBound(v[i], d, b, sec, tanFloor[i]);
                    bounds::reach(P, box.a, box.b, v[i].t, v[i].s, v[i].halfangle, -d, -b, L);
                    bounds::reach(P, box.a, box.b, v[i].t, v[i].s, v[i].halfangle, d, b, R);
                    for (int k = 0; k < 2; k++) {
                        Rail x = k ? box.side[t].r : box.side[t].l;
                        int z = 4 * i + (c << j) + (k << t);
                        left[z] = x.hi(v[i].t) - L;
                        right[z] = x.lo(v[i].t) + R;
                        high = max(high, right[z]);
                        low = min(low, left[z]);
                        nonempty |= right[z] > left[z];
                    }
                }
            if (!nonempty)
                continue;
            for (auto &s : grid[row]) {
                if (s.l >= high)
                    break;
                if (s.r <= low)
                    continue;
                Z net = 0, val[8];
                for (int i = 0; i < 8; i++) {
                    val[i] = min(s.r, right[i]) - max(s.l, left[i]);
                    net += val[i];
                }
                // Pick one subset over the whole box. The inequality
                // remains valid for any subset, even if a width is negative.
                if (net > 0)
                    for (int i = 0; i < 8; i++)
                        total[i] += Big(s.w) * val[i];
            }
        }
    }
}

// Fixed directions get a pair of outer and inner tests. All variables
// inside the varying-normal test are multiplied by P times the knot gap.
struct Tests {
    Z minIn[12], maxIn[12], minOut[12], maxOut[12];
    int piece;
    Z u[2], v[2], low[2][2], high[2][2];
    Tests(const Bounds &d, const Level (&s)[2]) {
        for (int j = 0; j < 6; j++) {
            Z z = knot[j], minr = 100 * G;
            // For a fixed normal the radius numerator is affine on this interval.
            assert(z * P <= 20 * s[0].t || 20 * s[1].t <= z * P);
            for (auto &w : s) {
                Z num = 20 * P + z * w.t + abs(z * P - 20 * w.t);
                minr = min(minr, Z(Big(G) * G * num / (2 * P * (w.s + 1))));
                assert(minr >= 0 && Big(2) * minr * P * (w.s + 1) <= Big(G) * G * num);
            }
            for (int a = 0; a < 2; a++) {
                Z p = a ? -z : 20, q = a ? 20 : z;
                Z l = (p < 0 ? d.r[0] : d.l[0]) * p + (q < 0 ? d.r[1] : d.l[1]) * q;
                Z r = (p < 0 ? d.l[0] : d.r[0]) * p + (q < 0 ? d.l[1] : d.r[1]) * q;
                int b = j + 6 * a;
                minIn[b] = r - minr;
                maxIn[b] = l + minr;
                minOut[b] = l - (abs(p) + abs(q)) * 710000000LL;
                maxOut[b] = r + (abs(p) + abs(q)) * 710000000LL;
            }
        }
        piece = s[0].t < P / 10 ? 3 : (s[0].t < 7 * P / 20 ? 4 : 5);
        Z inc = knot[piece + 1] - knot[piece], radius = s[0].s / 2;
        for (int i = 0; i < 2; i++) {
            Z m = s[i].t;
            u[i] = knot[piece + 1] * P - 20 * m;
            v[i] = 20 * m - knot[piece] * P;
            assert(u[i] >= 0 && v[i] >= 0 && u[i] + v[i] == inc * P && 2 * radius <= s[i].s);
            low[i][0] = inc * ((d.r[0] - radius) * P + m * d.r[1]);
            high[i][0] = inc * ((d.l[0] + radius) * P + m * d.l[1]);
            low[i][1] = inc * ((d.r[1] - radius) * P - m * d.l[0]);
            high[i][1] = inc * ((d.l[1] + radius) * P - m * d.r[0]);
        }
    }
    int test(const Tag &q) const {
        bool ok = true;
        for (int j : {9, 3, 0, 6, 2, 8, 4, 10, 1, 7, 5, 11}) {
            Z x = 20 * q.x[j];
            if (x < minOut[j] || x > maxOut[j])
                return -1;
            if (x < minIn[j] || x > maxIn[j])
                ok = false;
        }
        if (!ok)
            return 0;
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < 2; j++) {
                int a = piece + 6 * j;
                Z x = u[i] * q.x[a] + v[i] * (a == 11 ? -q.x[0] : q.x[a + 1]);
                if (x < low[i][j] || x > high[i][j])
                    return 0;
            }
        return 1;
    }
};
struct Pool {
    Z paid;
    vector<const Tag *> rest;
};
Pool scratch[57];
Z countBoxes = 0, leaves = 0, empties = 0;
int deepest = 0;
bool visit(Rectangle box, int depth, const Pool &source) {
    assert(0 <= box.a && box.a < box.b && box.b <= P);
    deepest = max(deepest, depth);
    countBoxes++;
    Level s[2] = {Level(box.a), Level(box.b)};
    for (Strip &st : box.side) {
        if (box.b <= P / 40) {
            if (st.l.c == H) {
                Z v = s[1].s + 1;
                Z m = Z(Big(G) * G * (G + v - (G * box.b + P - 1) / P) / (2 * v * (G + v)));
                bounds::wall(P, box.b, v, m);
                st.l.b = max(st.l.b, m);
            }
        } else {
            assert(!st.l.b && !st.r.b);
            st.l.c = max(st.l.c, s[0].span);
        }
        if (st.l.c > st.r.c || (st.l.c == st.r.c && st.l.b > st.r.b)) {
            assert((st.l.c - st.r.c) * P + (st.l.b - st.r.b) * box.a >= 0);
            assert((st.l.c - st.r.c) * P + (st.l.b - st.r.b) * box.b > 0);
            empties++;
            return true;
        }
        for (auto &k : s)
            assert((st.r.c - st.l.c) * P + (st.r.b - st.l.b) * k.t >= 0);
    }
    Bounds d(box);
    Cost total{};
    lines(box, d, s, total);
    auto base = *min_element(total.begin(), total.end());
    if (base + Big(G) * source.paid >= Big(G) * T) {
        leaves++;
        return true;
    }
    Pool &next = scratch[depth];
    next.paid = source.paid;
    next.rest.clear();
    Tests check(d, s);
    for (auto q : source.rest) {
        int z = check.test(*q);
        if (z > 0)
            next.paid += q->w;
        if (z == 0)
            next.rest.push_back(q);
    }
    if (base + Big(G) * next.paid >= Big(G) * T) {
        leaves++;
        return true;
    }
    if (depth >= 54 || box.b - box.a < 2)
        return false;
    Rectangle left = box, right = box;
    Z widest = -1;
    int j = 0;
    for (int i = 0; i < 2; i++) {
        auto a = box.side[i];
        Z size = (a.r.c - a.l.c) * P + abs(a.r.b - a.l.b) * (P / 10);
        if (size > widest)
            widest = size, j = i;
    }
    Z dt = box.b - box.a;
    Z penalty = dt * G;
    if (box.a >= P / 40)
        penalty += Z(Big(dt) * G * P / (5 * box.a));
    if (penalty >= widest) {
        left.b = right.a = (box.b + box.a) / 2;
    } else {
        auto z = box.side[j];
        Rail m = {(z.l.c + z.r.c) / 2, (z.l.b + z.r.b) / 2};
        left.side[j].r = m;
        right.side[j].l = m;
    }
    return visit(left, depth + 1, next) && visit(right, depth + 1, next);
}
// Layer decomposition via a monotone stack of heights.
void factor(int i, istream &in, Z &cost) {
    vector<pair<int, Z>> heights{{0, 0}};
    array<Z, 180> data{}, recovered{};
    for (int j = 0; j <= 180; j++) {
        Z newHeight = 0;
        if (j < 180) {
            assert(in >> newHeight);
            assert(0 <= newHeight && newHeight <= G);
            data[j] = newHeight;
            cost += 2 * newHeight;
        }
        int pos = j;
        while (heights.back().second > newHeight) {
            auto [k, v] = heights.back();
            heights.pop_back();
            Z w = v - max(newHeight, heights.back().second);
            grid[i].push_back({k * E, j * E, 20 * w});
            for (int a = k; a < j; a++)
                recovered[a] += w;
            pos = k;
        }
        if (heights.back().second < newHeight)
            heights.emplace_back(pos, newHeight);
    }
    assert(data == recovered);
    sort(grid[i].begin(), grid[i].end(),
         [](auto a, auto b) { return a.l != b.l ? a.l < b.l : a.r < b.r; });
}
int main(int argc, char **argv) {
    static_assert(G == bounds::G && T == 997500000 && E * 20 == G);
    if (argc != 5)
        return 1;
    ifstream in(argv[1]), source(argv[2]);
    int offset = stoi(argv[3]), stride = stoi(argv[4]);
    assert(0 <= offset && offset < stride && stride <= 64);
    Z cost = 0;
    for (int i = 0; i <= 180; i++)
        factor(i, in, cost);
    assert(cost == 65522775876LL);
    for (int i = 0; i < 6513 * 8; i++) {
        Tag q;
        assert(source >> q.w);
        assert(q.w > 0 && q.w <= G);
        for (auto &x : q.x) {
            assert(source >> x);
            assert(-22 * G <= x && x <= 22 * G);
        }
        cost += q.w;
        for (int x = 2; x < 18; x++)
            if (abs(q.x[3] - (2 * x + 1) * G / 8) <= G)
                for (int y = 2; y < 18; y++)
                    if (abs(q.x[9] - (2 * y + 1) * G / 8) <= G)
                        nearby[x][y].push_back(q);
    }
    string extra;
    assert(!(in >> extra) && !(source >> extra));
    assert(cost == 74804053508LL && cost < 75 * T);
    const Z angle[9] = {0, P / 40, P / 20, P / 10, P / 5, 7 * P / 20, P / 2, 3 * P / 4, P};
    int count = 0;
    for (int idx = offset; idx < 6400; idx += stride) {
        int x = 10 + idx % 80, y = 10 + idx / 80;
        Pool root{0, {}};
        for (auto &v : nearby[x / 5][y / 5])
            root.rest.push_back(&v);
        for (int a = 0; a < 8; a++) {
            vector<Strip> bands[2];
            for (int j = 0; j < 2; j++) {
                Z base = (j ? y : x) * E;
                Rail p{base, 0}, q{base, H}, r{base + E, -H}, s{base + E, 0};
                if (a == 0)
                    bands[j] = {{p, q}, {q, r}, {r, s}};
                else
                    bands[j] = {{p, s}};
            }
            for (auto i : bands[0])
                for (auto j : bands[1]) {
                    if (!visit({{i, j}, angle[a], angle[a + 1]}, 0, root)) {
                        cerr << "undecided " << x << " " << y << " " << a << endl;
                        return 1;
                    }
                    count++;
                }
        }
    }
    assert(count == 16 * ((6399 - offset) / stride + 1));
    assert(2 * (leaves + empties) == countBoxes + count);
    cout << "PASS " << offset << " " << count << " " << countBoxes << " " << leaves << " "
         << empties << " " << deepest << " " << cost << " " << 75 * T - cost << endl;
}
