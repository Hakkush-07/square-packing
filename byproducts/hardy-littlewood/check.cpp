// Centered Hardy-Littlewood inequality for squares. Witness check, C++17.
// g++ -std=c++17 -O3 check.cpp -o check && ./check background.txt
// All inequalities, areas and thresholds use integers. No input from the search.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <iterator>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using Z = int64_t;
using Wide = __int128_t;
int W, H, D, N;
constexpr int depth = 23;
Z M, heavy, light, A;
constexpr Z T = 178501425;
constexpr Z den = 100000000;
struct Box {
    int l, u, b, t;
    Z size() const { return Z(u - l) * (t - b); }
};
void check(bool ok, const char *why) {
    if (!ok)
        throw runtime_error(why);
}

// Validate coordinate ranges and pairwise disjoint interiors. Sweep by x,
// removing all intervals ending at x before adding the new intervals.
vector<Box> load(const char *name) {
    ifstream in(name);
    Z w, h, m, n, s;
    check(bool(in >> w >> h >> m >> n >> s), "missing header");
    check(w == 100000000 && h == 76343180 && m == 6428642373168800LL && n == 270922 &&
              s == 3986330677681563LL,
          "wrong parameters");
    W = w;
    D = w / 2;
    H = h;
    M = m;
    heavy = s;
    light = m - s;
    N = n;
    A = w * h;
    vector<Box> data(N);
    vector<array<int, 4>> events;
    for (auto &[l, u, b, t] : data) {
        check(bool(in >> l >> u >> b >> t), "truncated input");
        check(0 <= l && l < u && u <= D && 0 <= b && b < t && t <= H / 2, "bad rectangle");
        events.push_back({l, 1, b, t});
        events.push_back({u, -1, b, t});
    }
    string extra;
    check(!(in >> extra) && in.eof(), "trailing input");
    sort(events.begin(), events.end());
    set<pair<int, int>> active;
    for (auto [x, op, b, t] : events) {
        if (op == -1) {
            check(active.erase({b, t}) == 1, "missing interval");
            continue;
        }
        auto pos = active.lower_bound({b, t});
        if (pos != active.begin())
            check(prev(pos)->second <= b, "overlap below");
        if (pos != active.end())
            check(pos->first >= t, "overlap above");
        active.emplace(b, t);
    }
    check(active.empty(), "unfinished sweep");
    return data;
}

// F(x,y) is the background area in [0,x] x [0,y] in the first quarter.
// Each rectangle contributes four signed corners (u,v,e). Store the sums
// of e, e*u, e*v, e*u*v. A prefix yields sum e*(x-u)*(y-v) for u<x,v<=y.
struct Moments {
    Z a = 0, b = 0, c = 0;
    Wide d = 0;
    Moments operator+(Moments q) const { return {a + q.a, b + q.b, c + q.c, d + q.d}; }
    Z at(Z x, Z y) const { return Z((Wide(a) * x - b) * y - Wide(c) * x + d); }
};
struct Node {
    Moments sum;
    int left = 0, right = 0;
};
struct Background {
    vector<Node> v;
    vector<int> xs, ys, roots, tab;
    Z quarter = 0;
    // One persistent y-tree per prefix in sorted x order.
    int add(int i, int l, int r, int pos, Moments delta) {
        int j = int(v.size());
        Node copy = v[i];
        v.push_back(copy);
        v[j].sum = copy.sum + delta;
        if (l + 1 < r) {
            int mid = (l + r) / 2;
            if (pos < mid) {
                int z = add(copy.left, l, mid, pos, delta);
                v[j].left = z;
            } else {
                int z = add(copy.right, mid, r, pos, delta);
                v[j].right = z;
            }
        }
        return j;
    }
    Moments get(int i, int l, int r, int y) const {
        if (!i || ys[l] >= y)
            return {};
        if (ys[r - 1] <= y)
            return v[i].sum;
        int mid = (l + r) / 2;
        if (y <= ys[mid])
            return get(v[i].left, l, mid, y);
        return v[v[i].left].sum + get(v[i].right, mid, r, y);
    }
    Z F(int x, int y) const {
        if (!x || !y)
            return 0;
        int j = tab[x >> 4];
        while (j < int(xs.size()) && xs[j] < x)
            ++j;
        return get(roots[j], 0, int(ys.size()), y).at(x, y);
    }
    explicit Background(const vector<Box> &data) {
        vector<array<int, 3>> events;
        for (Box a : data) {
            auto [l, u, b, t] = a;
            quarter += a.size();
            events.push_back({l, b, 1});
            events.push_back({l, t, -1});
            events.push_back({u, b, -1});
            events.push_back({u, t, 1});
            ys.push_back(b);
            ys.push_back(t);
        }
        sort(events.begin(), events.end());
        sort(ys.begin(), ys.end());
        ys.erase(unique(ys.begin(), ys.end()), ys.end());
        v.reserve(22 * events.size() + 1);
        v.push_back({});
        roots.push_back(0);
        for (int k = 0; k < (int)events.size();) {
            auto [x, y, z] = events[k++];
            while (k < (int)events.size() && events[k][0] == x && events[k][1] == y)
                z += events[k++][2];
            if (!z)
                continue;
            xs.push_back(x);
            int p = int(lower_bound(ys.begin(), ys.end(), y) - ys.begin());
            int next =
                add(roots.back(), 0, int(ys.size()), p, {z, Z(z) * x, Z(z) * y, Wide(z) * x * y});
            roots.push_back(next);
        }
        for (int x = 0; x <= D; x += 16)
            tab.push_back(int(lower_bound(xs.begin(), xs.end(), x) - xs.begin()));
        check(F(D, H / 2) == quarter, "bad total");
    }
    // Signed integral from the origin on the periodic plane. Use the nearest
    // translate of the origin on each axis and reflect the remaining pieces.
    Z G(int x, int y) const {
        int i = (x + 3 * W + D) / W - 3, j = (y + 3 * H + H / 2) / H - 3;
        x -= i * W;
        y -= j * H;
        int s = x < 0 ? -1 : 1, t = y < 0 ? -1 : 1;
        x = abs(x);
        y = abs(y);
        check(x <= D && y <= H / 2, "fold error");
        Z out = s * t * F(x, y) + 4 * i * j * quarter;
        if (i)
            out += 2 * i * t * F(D, y);
        if (j)
            out += 2 * j * s * F(x, H / 2);
        return out;
    }
    Z area(Box a) const {
        auto [l, u, b, t] = a;
        Z out = G(u, t) - G(l, t) - G(u, b) + G(l, b);
        check(0 <= out && out <= a.size(), "area out of range");
        return out;
    }
};

struct Proof {
    const Background &base;
    Z added = 0, splits = 0, inBase = 0, extra = 0, total = 0, tests = 0;
    Z hits[6] = {};
    Z numer = 0, denom = 0;
    void visit(Box z, int n, int mask, Z rest) {
        auto [l, u, b, t] = z;
        int wide = u - l, tall = t - b;
        if (!rest) {
            inBase++;
            total += z.size();
            return;
        }
        int r[6] = {max(u, t),          max(D - l, t),
                    max({u, D - l, t}), max({u, D - l, H - b}),
                    max(D + u, H - b),  max(W - l, H - b)};
        Z ma[6] = {heavy, light, M, 2 * M, 2 * M + 2 * light, 2 * M + 2 * heavy};
        // The mask need not find every possible witness. Filtering a
        // candidate can only lead to paying for more exceptional area.
        int live = 0;
        for (int k = 0; k < 6; k++)
            if (mask & (1 << k)) {
                Z R = r[k];
                check(R > 0 && R <= W, "radius");
                Z q = 4 * R * R;
                Box core{int(u - R), int(l + R), int(t - R), int(b + R)};
                check(core.l <= core.u && core.b <= core.t, "empty");
                Z small = max(Z(0), R - max(wide, tall));
                if (Wide(ma[k]) * den < Wide(T - den) * 4 * small * small)
                    continue;
                ++tests;
                Z mass = ma[k] + base.area(core);
                if (Wide(mass) * den >= Wide(T) * q) {
                    if (!denom || Wide(mass) * denom < Wide(numer) * q) {
                        numer = mass;
                        denom = q;
                    }
                    ++hits[k];
                    total += z.size();
                    return;
                }
                if (Wide(mass + q - core.size()) * den >= Wide(T) * 4 * small * small)
                    live |= 1 << k;
            }
        if (!live || n == depth) {
            ++extra;
            added += rest;
            total += z.size();
            return;
        }
        ++splits;
        int x = (l + u) / 2, y = (b + t) / 2;
        check(l < x && x < u && b < y && y < t, "children");
        // When the parent has no base area, neither does a child.
        for (Box s : {Box{l, x, b, y}, Box{x, u, b, y}, Box{l, x, y, t}, Box{x, u, y, t}})
            visit(s, n + 1, live, (rest == z.size() ? s.size() : s.size() - base.area(s)));
    }
};
int main(int argc, char **argv) {
    check(argc == 2, "need background.txt");
    Background base(load(argv[1]));
    cerr << "Ready " << base.v.size() << " t=" << T << " cost " << M + 4 * base.quarter << endl;
    Proof p{base};
    p.visit({0, D, 0, H / 2}, 0, 63, A / 4 - base.quarter);
    Z leaves = p.extra + p.inBase;
    for (auto t : p.hits) {
        cout << t << " ";
        leaves += t;
    }
    check(leaves == 3 * p.splits + 1 && p.total == A / 4, "coverage");
    cout << endl
         << "leaves " << leaves << " base " << p.inBase << " extra " << p.extra << " tests "
         << p.tests << endl;
    Z P = M + 4 * (base.quarter + p.added);
    cout << "T " << T << " P " << P << " base " << base.quarter << " supp " << p.added
         << " spare " << A - P << " min " << p.numer << "/" << p.denom << endl;
    check(P == 7634316599575140LL && P < A, "cost");
    cout << "period " << W << " " << H << "\natom 0 0 " << heavy << "\natom " << D << " 0 "
         << light << "\nthreshold " << T << " " << den << "\ncost " << P << "\n";
    check(Wide(T) * A > Wide(178501457) * P, "claimed ratio");
    cout << "counts " << leaves << " " << p.inBase << " " << p.extra;
    for (auto z : p.hits)
        cout << " " << z;
    cout << " " << base.quarter << " " << p.added << endl;
    cout << "PASS  c2 > 1.78501457" << endl;
}
