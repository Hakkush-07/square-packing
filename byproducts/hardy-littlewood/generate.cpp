// Optional floating-point search. This is separate from both proof checkers.
// Build with g++ -O3 -march=native -std=c++17 generate.cpp -o generate
// Run ./generate > trial.txt and check trial.txt independently.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
// The prefix sum uses cell counts. Scale to physical area at each call.
struct Cdf {
    int N, n;
    vector<double> A;
    Cdf(int N) : N(N), n(N + 1), A(n * n) {}
    void set(vector<double> &g) {
        for (int i = 1; i <= N; i++) {
            double r = 0;
            for (int j = 1; j <= N; j++) {
                r += g[(i - 1) * N + j - 1];
                A[i * n + j] = A[(i - 1) * n + j] + r;
            }
        }
    }
    // Signed integral of periodic, evenly reflected cell densities.
    inline double at(double x, double y) {
        int a = (int)(x + 8.5) - 8, b = (int)(y + 8.5) - 8;
        x -= a;
        y -= b;
        int i = a % 2 ? 2 * a + 2 : 2 * a, j = b % 2 ? 2 * b + 2 : 2 * b;
        i = (int)floor((x + a + 1) * .5) * 2;
        j = (int)floor((y + b + 1) * .5) * 2;
        x += a - i;
        y += b - j;
        double s = 1, t = 1;
        if (x < 0)
            s = -1, x = -x;
        if (y < 0)
            t = -1, y = -y;
        x *= N;
        y *= N;
        a = min(int(x), N - 1);
        b = min(int(y), N - 1);
        x -= a;
        y -= b;
        double *p = &A[a * n + b];
        double T =
            s * t * ((1 - x) * ((1 - y) * p[0] + y * p[1]) + x * ((1 - y) * p[n] + y * p[n + 1]));
        if (i)
            T += i * t * ((1 - y) * A[N * n + b] + y * A[N * n + b + 1]);
        if (j)
            T += j * s * ((1 - x) * A[a * n + N] + x * A[a * n + N + n]);
        return T + i * j * A[N * n + N];
    }
    inline double get(double x, double y, double r, double q) {
        return at(x + r, y + q) - at(x - r, y + q) - at(x + r, y - q) + at(x - r, y - q);
    }
};
struct Point {
    double x, y;
};
struct Plane {
    double dx, dy, b, v0, v1;
    inline Plane() {}
    inline Plane(double a, double b, double c, double d) {
        dx = .5 * (b + d - a - c);
        dy = .5 * (c + d - a - b);
        this->b = .25 * (a + b + c + d) - .5 * (dx + dy);
        double z = (a + b + c + d) / 4, l = .5 * (abs(dx) + abs(dy));
        v0 = z - l;
        v1 = z + l;
    }
    inline double operator()(Point p) const { return p.x * dx + p.y * dy + b; }
};
struct Poly {
    int n;
    Point p[32];
    inline void split(Plane const &a, double t, Poly &lo, Poly &hi) const {
        lo.n = hi.n = 0;
        if (!n)
            return;
        Point u = p[n - 1];
        double f = a(u) - t;
        for (int i = 0; i < n; i++) {
            Point v = p[i];
            double g = a(v) - t;
            if ((f < 0) != (g < 0)) {
                double q = f / (f - g);
                Point w{u.x + (v.x - u.x) * q, u.y + (v.y - u.y) * q};
                lo.p[lo.n++] = w;
                hi.p[hi.n++] = w;
            }
            if (g < 0)
                lo.p[lo.n++] = v;
            else
                hi.p[hi.n++] = v;
            u = v;
            f = g;
        }
    }
    inline double area() const {
        if (n < 3)
            return 0;
        Point u = p[n - 1];
        double r = 0;
        for (int i = 0; i < n; i++) {
            Point v = p[i];
            r += u.x * v.y - u.y * v.x;
            u = v;
        }
        return r * .5;
    }
};
// Clip the unit parameter cell by linearized inequalities in pairs.
struct Cell {
    int id;
    double v0, v1;
    Plane p[12];
    double rec(double v, int i, Poly const &q) const {
        if (!q.n)
            return 0;
        while (i < 12 && (p[i].v1 <= v || p[i + 1].v1 <= v))
            i += 2;
        if (i == 12)
            return q.area();
        if (p[i].v0 > v && p[i + 1].v0 > v)
            return 0;
        Poly a, b, c, d;
        if (p[i].v0 <= v && p[i + 1].v0 <= v) {
            q.split(p[i], v, a, b);
            b.split(p[i + 1], v, c, d);
            return rec(v, i + 2, a) + rec(v, i + 2, c);
        }
        const auto &plane = p[i + (p[i].v0 > v)];
        if (i >= 10 || (i >= 8 && (p[10].v1 <= v || p[11].v1 <= v))) {
            double dx = abs(plane.dx), dy = abs(plane.dy), h = v - plane.v0;
            double u = min(dx, dy), w = max(dx, dy);
            if (q.n == 4 && q.p[2].x == 1 && q.p[2].y == 1 && q.p[0].x == 0 && q.p[0].y == 0 &&
                q.p[1].x == 1 && q.p[1].y == 0 && q.p[3].x == 0 && q.p[3].y == 1) {
                if (h <= 0)
                    return 0;
                if (h >= u + w)
                    return 1;
                if (h < u)
                    return h * h / (2 * u * w);
                if (h > w)
                    return 1 - (u + w - h) * (u + w - h) / (2 * u * w);
                return (h - u * .5) / w;
            }
        }
        q.split(plane, v, a, b);
        return rec(v, i + 2, a);
    }
    double frac(double z) const {
        if (z <= v0)
            return 0;
        if (z >= v1)
            return 1;
        return rec(z, 0, {4, {{0, 0}, {1, 0}, {1, 1}, {0, 1}}});
    }
};
struct State {
    double v[12];
};
vector<double> final_density;
double solve(double H, double M, double w, int N, int verbose) {
    int n = N + 1;
    Cdf cdf(N);
    vector<double> g(N * N);
    vector<State> val(n * n);
    vector<int> redo, live;
    vector<Cell> clip;
    double c = 1.7845;
    double avg = 1.0 / (N * N);
    for (int i = 0; i < N; i++)
        for (int j = 0; j < N; j++) {
            double x = (i + .5) / N, y = (j + .5) / N;
            x = 2 * min(x, 1 - x);
            g[i * N + j] = (x > max(.059, .148 - .103 * y) && y > (x < .763 ? .58 : .834) &&
                            y < (x < .304 ? 1. : .86 - .011 * x));
            live.push_back(i * N + j);
        }
    for (int k = 0; k < 16; k++) {
        cdf.set(g);
        double tol = k == 0   ? .35
                     : k == 1 ? .10
                     : k == 2 ? .025
                     : k == 3 ? .005
                     : k == 4 ? .0008
                     : k == 5 ? .0002
                     : k == 6 ? .00005
                              : .000015;
        auto eval = [&](int ij) {
            double x = double(ij / n) / N, y = double(ij % n) / N;

            x *= 2;
            // Axis distances to columns / rows used in the six possible tests.
            double u[6] = {x, H * y, 2 - x, H * (2 - y), 2 + x, 4 - x};
            double t[6], a[6];
            for (int l = 0; l < 6; l++) {
                t[l] = u[l] > .35 ? H / (u[l] * u[l]) : 10;
                a[l] = u[l] > .35 ? cdf.get(x * .5, y, u[l] * .5, u[l] / H) * (.5 * avg) : 0;
            }
            int l = x < 1 ? 2 : 0;
            auto v = val[ij].v;
            v[0] = t[0] * (a[0] + (1 + w) * M);
            v[1] = t[1] * (a[1] + (1 + w) * M);
            v[2] = t[2] * (a[2] + (1 - w) * M);
            v[3] = t[1] * (a[1] + (1 - w) * M);
            v[4] = t[l] * (a[l] + 2 * M);
            v[5] = t[1] * (a[1] + 2 * M);
            v[6] = t[l] * (a[l] + 4 * M);
            v[7] = t[3] * (a[3] + 4 * M);
            v[8] = t[4] * (a[4] + (6 - 2 * w) * M);
            v[9] = t[3] * (a[3] + (6 - 2 * w) * M);
            v[10] = t[5] * (a[5] + (6 + 2 * w) * M);
            v[11] = t[3] * (a[3] + (6 + 2 * w) * M);
        };
        if (k == 0) {
            for (int i = 0; i < n * n; i++) {
                eval(i);
            }
        } else {
            for (int idx : live) {
                int i = idx + idx / N;
                eval(i);
                eval(i + 1);
                eval(i + n);
                eval(i + n + 1);
            }
        }
        // Keep only cells close to the moving boundary after early iterations.
        int full = 0;
        clip.clear();
        for (double a : g)
            if (a == 1)
                full++;
        int count = 0;
        for (int idx : live) {
            if (g[idx] == 1)
                full--;
            Cell s;
            s.id = idx;
            s.v0 = s.v1 = 0;
            int i = idx + idx / N;
            for (int j = 0; j < 12; j++)
                s.p[j] =
                    Plane(val[i].v[j], val[i + n].v[j], val[i + 1].v[j], val[i + n + 1].v[j]);
            for (int j = 0; j < 12; j += 2) {
                s.v0 = max(s.v0, min(s.p[j].v0, s.p[j + 1].v0));
                s.v1 = max(s.v1, min(s.p[j].v1, s.p[j + 1].v1));
            }
            if (s.v1 < c - tol)
                full++, g[idx] = 1;
            else if (s.v0 > c + tol)
                g[idx] = 0;
            else {
                clip.push_back(s);
                live[count++] = idx;
            }
        }
        live.resize(count);
        // Adjust the quantile to keep background fraction 1-M.
        double lo = c - tol, hi = c + tol, target = (1 - M) / avg - full;

        for (int it = 0; it < 42; it++) {
            double t = (lo + hi) * .5, total = 0;
            for (const auto &q : clip)
                total += q.frac(t);
            if (abs(total - target) * avg < 2e-12) {
                lo = t;
                break;
            }
            if (total < target)
                lo = t;
            else
                hi = t;
            if (hi - lo < 1e-12)
                break;
        }
        double diff = 0;
        for (auto &q : clip) {
            double D = q.frac(lo);
            diff += abs(g[q.id] - D);
            g[q.id] = D;
        }
        if (verbose > 1)
            fprintf(stderr, "  %d %.12f  (%9.3g) diff %.12g active %zu\n", k, lo, lo - c,
                    diff * avg, live.size());
        c = lo;
        if (diff * avg < 2e-11)
            break;
    }
    if (verbose)
        fprintf(stderr, "N=%d H=%.10f M=%.10f => %.12f\n", N, H, M, c);
    final_density.swap(g);
    return c;
}

// Readout of the proposed background. Units here are integer coordinates.
#include <array>
#include <map>
#include <set>
#include <tuple>
using ll = long long;
using Rect = array<int, 4>;
const int W = 100000000;
int H;
ll M, m1, m2;
int n;
double C;
Cdf *f;
double surplus(double x, double y) {
    const double a = .5 * W, b = .5 * H, fac = a * b / (n * n);
    double val = -1e99;
    auto test = [&](double r, ll p) {
        double baseline = p - 4 * C * r * r;
        if (baseline + 4 * r * r <= val)
            return;
        val = max(val, baseline + fac * f->get(x / a, y / b, r / a, r / b));
    };
    test(max(x, y), m1);
    test(max(a - x, y), m2);
    test(max({x, a - x, y}), M);
    test(max({x, a - x, H - y}), 2 * M);
    test(max(a + x, H - y), 2 * M + 2 * m2);
    test(max(W - x, H - y), 2 * M + 2 * m1);
    return val;
}
vector<Rect> bg;
int depth;
void visit(int l, int u, int b, int t, int k) {
    double x = (l + u) * .5, y = (t + b) * .5, h = max(u - l, t - b) * .5;
    double val = surplus(x, y);
    // search only
    double lim = 14. * W * h;
    if (val > lim)
        return;
    if (k == 0 || val < -lim) {
        if (val < 0)
            bg.push_back({l, u, b, t});
        return;
    }
    int m = (l + u) / 2, d = (t + b) / 2;
    visit(l, m, b, d, k - 1);
    visit(m, u, b, d, k - 1);
    visit(l, m, d, t, k - 1);
    visit(m, u, d, t, k - 1);
}
vector<Rect> merge(vector<Rect> a) {
    for (int pass = 0; pass < 4; pass++) {
        for (auto &r : a)
            rotate(r.begin(), r.begin() + 2, r.end());
        sort(a.begin(), a.end());
        vector<Rect> v;
        for (auto r : a) {
            if (v.size() && v.back()[0] == r[0] && v.back()[1] == r[1] && v.back()[3] == r[2])
                v.back()[3] = r[3];
            else
                v.push_back(r);
        }
        a.swap(v);
    }
    return a;
}

int main() {
    // Lattice spacing 1, vertical period 1.5268636. A second column halves
    // the horizontal spacing relative to a full period.
    const double h = 1.5268636, p = .8420716, w = .24017808;
    n = 2200;
    C = 1.78501492;
    depth = 20;
    solve(h, p, w, n, 1);
    H = 76343180;
    M = 6428642373168800LL;
    m1 = 3986330677681563LL;
    m2 = M - m1;
    Cdf integral(n);
    f = &integral;
    f->set(final_density);
    visit(0, W / 2, 0, H / 2, depth);
    auto a = merge(bg);
    printf("%d %d %lld %zu\n%lld\n", W, H, M, a.size(), m1);
    for (auto [l, u, b, t] : a)
        printf("%d %d %d %d\n", l, u, b, t);
}
