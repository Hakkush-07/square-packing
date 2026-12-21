// Tilt 0<t<=1/N. Integer units for intercepts and end values.
// A rail is q+v*t+w*t*t; store q,v,w in units of 1/G.
// The wall grid is built separately by verify.py.
// Input masses are integrated over one tenth. Coordinates and densities use scale G.
// Vertices are ordered by tilt, abscissa and ordinate, with the ordinate fastest.
#ifdef NDEBUG
#error This proof requires assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using I = long long;
using W = __int128;
constexpr I G = 1000000000, H = G / 2, E = G / 10, P = 58 * E, N = 512, S = G / 4 - 1000;

struct Rail {
    I q, v, w;
    Rail operator-() const { return {-q, -v, -w}; }
};
struct Band {
    Rail a, b;
};

I floorDiv(I u, I d) { return u >= 0 ? u / d : -((-u + d - 1) / d); }
I ceilDiv(I u, I d) { return -floorDiv(-u, d); }
I lower(Rail a, int i) {
    I q = a.q + (i ? floorDiv(a.v + floorDiv(min(0LL, a.w), N), N) : 0);
    assert(W(q - a.q) * N * N <= i * (a.v * N + min(0LL, a.w)));
    return q;
}
I upper(Rail a, int i) { return -lower(-a, i); }

// Lower endpoints of two affine functions on [0,1/N]. The minimum of
// their interpolations dominates the interpolation of the minima.
I cap(Rail a, I h, int i) {
    I l = H + h - a.q;
    assert(0 <= l && l <= G);
    I u =
        H + (i ? floorDiv(a.q - h + floorDiv(min(0LL, S + a.v + floorDiv(min(0LL, a.w), N)), N), N)
               : 0);
    I v = l * N - a.v + (i ? floorDiv(S - a.w, N) : 0);
    I value = min(u, v);
    // Check both polynomial inequalities before division (quadratic_rails).
    assert(W(value - H) * N * N * N <=
           i * (W(a.q - h) * N * N + min(0LL, (S + a.v) * N + min(0LL, a.w))));
    assert(W(value + a.v) * N <= W(l) * N * N + i * (S - a.w));
    return value;
}

struct Piece {
    I l, r, w;
};
vector<Piece> lines[151];
I mass[151][150];
void split(int p, int i, int j, I base) {
    if (i == j)
        return;
    int m = min_element(mass[p] + i, mass[p] + j) - mass[p];
    I v = mass[p][m];
    if (v > base)
        lines[p].push_back({i * E, j * E, 10 * (v - base)});
    split(p, i, m, v);
    split(p, m + 1, j, v);
}

// Include an entire signed term at every vertex or discard the whole term.
struct Accumulator {
    W total[8] = {};
    vector<array<W, 8>> more;
    void add(array<W, 8> &z) {
        if (*min_element(z.begin(), z.end()) >= 0)
            for (int i = 0; i < 8; i++)
                total[i] += z[i];
        else if (*max_element(z.begin(), z.end()) > 0)
            more.push_back(z);
    }
    bool pass() {
        W goal = W(G) * G;
        while (true) {
            W m = *min_element(total, total + 8);
            if (m >= goal)
                return true;
            int r = -1;
            for (int i = 0; i < (int)more.size(); i++) {
                W u = goal;
                for (int j = 0; j < 8; j++)
                    u = min(u, total[j] + more[i][j]);
                if (u > m) {
                    m = u;
                    r = i;
                }
            }
            if (r < 0)
                return false;
            for (int j = 0; j < 8; j++)
                total[j] += more[r][j];
            more[r] = more.back();
            more.pop_back();
        }
    }
};

void axis(Accumulator &acc, Band tang, Band norm, bool vertical, bool core = false) {
    Rail x[] = {tang.a, tang.b}, y[] = {norm.a, norm.b};
    for (int k = (norm.b.q - H + E - 1) / E; k <= (norm.a.q + H) / E; k++) {
        if (lines[k].empty() || (core && k % 10 == 0))
            continue;
        I h = k * E;
        I left[8], right[8];
        for (int i = 0; i < 2; i++)
            for (int u = 0; u < 2; u++) {
                I hi = cap(y[u], h, i), lo = cap(-y[u], -h, i);
                if (vertical)
                    swap(hi, lo);
                for (int j = 0; j < 2; j++) {
                    int m = 4 * i + (vertical ? 2 * u + j : 2 * j + u);
                    right[m] = lower(x[j], i) + hi;
                    left[m] = upper(x[j], i) - lo;
                }
            }
        for (auto s : lines[k]) {
            array<W, 8> a;
            for (int i = 0; i < 8; i++)
                a[i] = W(min(s.r, right[i]) - max(s.l, left[i])) * s.w;
            acc.add(a);
        }
    }
}

I nodes = 0;
I maxDepth = 0, cores = 0, triangles = 0;
bool ordered(Rail a, Rail b) {
    if (a.q == b.q)
        return (b.v - a.v) * N + min(0LL, b.w - a.w) >= 0;
    return b.q > a.q && (b.q - a.q) * N * N + min(0LL, b.v - a.v) * N + min(0LL, b.w - a.w) >= 0;
}

bool prove(Band x, Band y, int n = 0) {
    assert(ordered(x.a, x.b) && ordered(y.a, y.b));
    for (auto c : {x.a, x.b, y.a, y.b})
        assert(abs(c.v) <= H && abs(c.w) <= G);
    nodes++;
    maxDepth = max<I>(maxDepth, n);
    if (y.a.q >= 63 * E)
        return true; // cap lemma
    Accumulator a;
    axis(a, x, y, false);
    axis(a, y, x, true);
    if (y.b.q >= 53 * E) {
        assert(y.a.q >= 52 * E);
        Rail Y[] = {y.a, y.b};
        array<W, 8> patch;
        for (int j = 0; j < 8; j++) {
            int i = j / 4;
            I v = lower(Y[j % 2], i);
            I f = v - P;
            I h = H + f + (i ? -ceilDiv(G, 2 * N * N) : 0);
            if (y.b.q > 62 * E && i)
                h -= ceilDiv(H, N);
            assert(W(h - H - f) * 2 * N * N <= -W(i) * (G + (y.b.q > 62 * E ? G*N : 0)));
            patch[j] = W(G) * min(G, h);
        }
        a.add(patch);
    }
    if (a.pass())
        return true;
    // Integrate the common contribution of all integer verticals once.
    // Every horizontal chord in the central part has length >= 1.
    if (y.a.q >= H && y.b.q <= H + E) {
        Accumulator d;
        axis(d, x, y, false);
        axis(d, y, x, true, true);
        I s = 0;
        for (int j = 0; j < 10; j++)
            s += mass[70][j];
        for (int j = 0; j < 8; j++) {
            I i = j / 4;
            Rail Y = (j % 2) ? y.b : y.a;
            d.total[j] += W(G) * s -
                          W(10 * max(mass[70][0], mass[70][1])) *
                              (upper(Y, i) - H + (i ? ceilDiv(501 * G, 1000 * N) : 0)) -
                          W(10 * mass[70][9]) * (i ? ceilDiv(G, 2 * N * N) : 0);
        }
        if (d.pass()) {
            ++cores;
            return true;
        }
    }
    if (y.b.q < 53 * E && (x.a.q == x.b.q) != (y.a.q == y.b.q)) {
        // Exclude one corner at both tilts. The remaining triangles across a
        // diagonal cover the entire rectangle, with possibly different subsets.
        auto cut = [&](int k) {
            Accumulator b;
            axis(b, x, y, false);
            axis(b, y, x, true);
            b.total[k] = b.total[k + 4] = W(G) * G * 10;
            for (auto &p : b.more)
                p[k] = p[k + 4] = 0;
            return b.pass();
        };
        if ((cut(0) && cut(3)) || (cut(1) && cut(2))) {
            ++triangles;
            return true;
        }
    }

    if (n >= 30 || nodes > 3000000)
        return false;
    auto size = [](Band r) {
        return N * N * abs(r.a.q - r.b.q) + N * abs(r.a.v - r.b.v) + abs(r.a.w - r.b.w);
    };
    bool splitX = size(x) > size(y);
    Band v = splitX ? x : y;
    Rail m{(v.a.q + v.b.q) / 2, (v.a.v + v.b.v) / 2, (v.a.w + v.b.w) / 2};
    if (splitX)
        return prove({v.a, m}, y, n + 1) && prove({m, v.b}, y, n + 1);
    return prove(x, {v.a, m}, n + 1) && prove(x, {m, v.b}, n + 1);
}

vector<Band> bands(int i) {
    I k = i * E;
    vector<Rail> r;
    for (int j = 0; j < 11; j++) {
        I v = j <= 5 ? j * E : (j - 11) * E, q = j <= 5 ? k : k + E;
        if (j != 0)
            r.push_back({q, v, (j == 5 && i == 5) ? -251 * G / 1000 : -G});
        r.push_back({q, v, 0});
        r.push_back({q, v, G});
    }
    r.push_back({k + E, 0, -G});
    r.push_back({k + E, 0, 0});
    vector<Band> boxes;
    for (size_t j = 1; j < r.size(); j++) {
        auto a = r[j - 1], b = r[j];
        if (i == 5 && a.q == H && a.v < H)
            continue;
        boxes.push_back({a, b});
    }
    assert(boxes.size() == (i == 5 ? 19 : 33));
    for (size_t j = 1; j < boxes.size(); j++) {
        Rail a = boxes[j-1].b, b = boxes[j].a;
        assert(a.q == b.q && a.v == b.v && a.w == b.w);
    }
    assert(boxes[0].a.v == (i == 5 ? H : 0));
    assert(boxes[0].a.w == (i == 5 ? -251 * G / 1000 : 0));
    assert(boxes[0].a.q == k && r.back().q == k + E && !r.back().v && !r.back().w);
    return boxes;
}

int main(int argc, char **argv) {
    static_assert(N == 512 && S == 249999000 && G == 1000000000 && P == 5800000000LL);
    assert(argc == 4);
    ifstream input(argv[1]);
    for (int p = 0; p <= 150; p++) {
        for (int j = 0; j < 150; j++) {
            assert(input >> mass[p][j]);
            assert(mass[p][j] >= 0 && mass[p][j] <= G);
        }
        split(p, 0, 150, 0);
        I restore[150] = {};
        for (auto t : lines[p])
            for (int j = t.l / E; j < t.r / E; j++)
                restore[j] += t.w;
        for (int j = 0; j < 150; j++)
            assert(restore[j] == 10 * mass[p][j]);
    }
    input >> ws;
    assert(input.eof());
    // The joint estimate credits the same mass at every integer vertical.
    for (int j = 0; j < 58; j++)
        for (int p : {60, 80, 90})
            assert(mass[p][j] == mass[70][j]);
    const int lo = atoi(argv[2]), hi = atoi(argv[3]);
    assert(5 <= lo && lo < hi && hi <= 65);
    I parts = 0;
    for (int j = lo; j < hi; j++)
        for (int i = 70; i < 80; i++) {
            for (auto x : bands(i))
                for (auto y : bands(j)) {
                    if (!prove(x, y)) {
                        cerr << "Unresolved " << i << " " << j << endl;
                        return 1;
                    }
                    parts++;
                }
        }
    assert(parts == 10 * 33 * (33 * (hi - lo) - 14 * (lo == 5)));
    cout << "PASS small [" << lo << "," << hi << ") parts " << parts << " nodes " << nodes
         << " depth " << maxDepth << " core " << cores << " triangle " << triangles << endl;
}
