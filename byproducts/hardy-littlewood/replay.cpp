// Independent area replay for the refined two-column certificate.
// g++ -O3 -std=c++17 replay.cpp -o replay && ./replay background.txt
// Integrate horizontal runs by persistent prefix lengths and reflect queries
// on both axes. Count the atoms explicitly. The checker fixes the parameters.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>
using namespace std;
using I = int64_t;
using Wide = __int128_t;
constexpr I scale = 100000000;
struct Box {
    I l, u, b, t;
};

void require(bool ok, const char *msg) {
    if (!ok)
        throw runtime_error(msg);
}
I floor_div(I x, I m) {
    return x / m - (x % m < 0);
}
// Number of multiples of m in [a,b], including endpoint atoms.
I count_multiples(I a, I b, I m) {
    return floor_div(b, m) - floor_div(a - 1, m);
}
struct Strip {
    I bottom, top;
    vector<pair<I, I>> runs;
    I left_length(I x) const {
        I len = 0;
        for (auto [l, u] : runs) {
            if (x <= l)
                break;
            len += min(u, x) - l;
        }
        return len;
    }
};
class Background {
    I w, h; // half-periods
    vector<I> xs, ys;
    vector<Strip> rows;

    // A strip has a sorted list of nonoverlapping horizontal intervals.
    // At a common y, remove all ending rectangles before adding new ones.
    void sweep(const vector<Box> &boxes) {
        vector<tuple<I, int, I, I>> events;
        xs = {0, w};
        for (auto [l, u, b, t] : boxes) {
            require(0 <= l && l < u && u <= w && 0 <= b && b < t && t <= h, "bad rectangle");
            xs.push_back(l);
            xs.push_back(u);
            events.emplace_back(b, 1, l, u);
            events.emplace_back(t, -1, l, u);
            base += (u - l) * (t - b);
            require(base <= w * h, "base area too large");
        }
        sort(xs.begin(), xs.end());
        xs.erase(unique(xs.begin(), xs.end()), xs.end());
        sort(events.begin(), events.end());
        set<pair<I, I>> active;
        I y = 0, measured = 0;
        auto emit = [&](I next) {
            if (y == next)
                return;
            ys.push_back(y);
            rows.push_back({y, next, {}});
            auto &runs = rows.back().runs;
            for (auto [l, u] : active) {
                require(runs.empty() || runs.back().second <= l, "overlap");
                if (!runs.empty() && runs.back().second == l)
                    runs.back().second = u;
                else
                    runs.emplace_back(l, u);
                measured += (u - l) * (next - y);
            }
            y = next;
        };
        for (auto [v, op, l, u] : events) {
            emit(v);
            if (op == 1)
                require(active.emplace(l, u).second, "duplicate interval");
            else
                require(active.erase({l, u}) == 1, "unmatched interval");
        }
        require(active.empty(), "incomplete sweep");
        emit(h);
        require(measured == base, "sweep area mismatch");
    }

    // Version i accumulates the first i completed strips. An interval
    // [l,u] of height z adds z(x-l)_+ minus z(x-u)_+ to F(x,y).
    struct Node {
        I a = 0, b = 0;
        int left = 0, right = 0;
    };
    vector<Node> tree;
    vector<int> roots, tab;
    int add(int root, int lo, int hi, int k, I dh) {
        Node copy = tree[root];
        copy.a += dh;
        copy.b += xs[k] * dh;
        int id = int(tree.size());
        tree.push_back(copy);
        if (hi - lo > 1) {
            int mid = (lo + hi) / 2;
            if (k < mid) {
                int left = add(copy.left, lo, mid, k, dh);
                tree[id].left = left;
            } else {
                int right = add(copy.right, mid, hi, k, dh);
                tree[id].right = right;
            }
        }
        return id;
    }
    void build() {
        tree.reserve(16000000);
        tree.push_back({});
        roots.push_back(0);
        int p = 0;
        for (const Strip &s : rows) {
            for (auto [x, y] : s.runs) {
                int i = lower_bound(xs.begin(), xs.end(), x) - xs.begin();
                int j = lower_bound(xs.begin(), xs.end(), y) - xs.begin();
                p = add(p, 0, xs.size(), i, s.top - s.bottom);
                p = add(p, 0, xs.size(), j, s.bottom - s.top);
            }
            roots.push_back(p);
        }
        for (int y = 0; y <= h; y += 16)
            tab.push_back(int(upper_bound(ys.begin(), ys.end(), y) - ys.begin()) - 1);
    }
    I prefix(I x, I y) const {
        if (!x || !y)
            return 0;
        int row = tab[y >> 4];
        while (row + 1 < int(ys.size()) && ys[row + 1] <= y)
            ++row;
        I vol = (y - rows[row].bottom) * rows[row].left_length(x);
        int p = roots[row], lo = 0, hi = xs.size();
        while (p && x > xs[lo]) {
            if (x >= xs[hi - 1]) {
                vol += x * tree[p].a - tree[p].b;
                break;
            }
            int mid = (lo + hi) / 2;
            if (x <= xs[mid])
                p = tree[p].left, hi = mid;
            else {
                auto &t = tree[tree[p].left];
                vol += t.a * x - t.b;
                p = tree[p].right;
                lo = mid;
            }
        }
        return vol;
    }
    // Fold an interval into a signed sum of at most three prefixes in
    // [0,m]. An integral from 0 to z consists of two half-periods per
    // nearest period, followed by a signed remainder from the nearest
    // period origin. Reflection gives the same rule on both sides.
    struct Part {
        I length, weight;
    };
    static array<Part, 3> fold(I a, I b, I m) {
        I i = floor_div(a + m, 2 * m), j = floor_div(b + m, 2 * m);
        I x = a - 2 * m * i, y = b - 2 * m * j;
        return {{{m, 2 * (j - i)}, {abs(x), x < 0 ? 1 : -1}, {abs(y), y < 0 ? -1 : 1}}};
    }

  public:
    I base = 0;
    Background(I W, I H, const vector<Box> &boxes) : w(W / 2), h(H / 2) {
        sweep(boxes);
        build();
        require(prefix(w, h) == base, "prefix area mismatch");
    }
    I area(Box q) const {
        auto X = fold(q.l, q.u, w), Y = fold(q.b, q.t, h);
        Wide result = 0;
        for (auto [x, c] : X)
            if (c && x)
                for (auto [y, d] : Y)
                    if (d && y)
                        result += Wide(c) * d * prefix(x, y);
        require(0 <= result && result <= (q.u - q.l) * (q.t - q.b), "bad area");
        return I(result);
    }
};

struct Check {
    const Background &bg;
    I W, H, M, m1, threshold;
    I supplemental = 0, covered = 0, skipped = 0;
    I split = 0, nbase = 0, nmore = 0;
    array<I, 6> successes{};
    void visit(Box tile, I depth, int live = 63, bool bare = false) {
        auto [l, u, b, t] = tile;
        I size = (u - l) * (t - b);
        const I m2 = M - m1;
        I overlap = bare ? 0 : bg.area(tile);
        if (overlap == size) {
            ++nbase;
            skipped += size;
            return;
        }
        int next = 0;
        const int tests = m2 ? 6 : 4;
        // Each entry specifies a guaranteed mass and a test radius.
        array<pair<I, I>, 6> candidates;
        if (m2) {
            candidates = {{{m1, max(u, t)},
                           {m2, max(W / 2 - l, t)},
                           {M, max({u, W / 2 - l, t})},
                           {2 * M, max({u, W / 2 - l, H - b})},
                           {2 * M + 2 * m2, max(W / 2 + u, H - b)},
                           {2 * M + 2 * m1, max(W - l, H - b)}}};
        } else {
            candidates = {{{M, max(u, t)},
                           {2 * M, max(W - l, t)},
                           {4 * M, max(W - l, H - b)},
                           {6 * M, max(W + u, H - b)}}};
        }
        for (int j = 0; j < tests; ++j) {
            if (!(live >> j & 1))
                continue;
            auto [promised, r] = candidates[j];
            I lo = max(I(0), r - max(u - l, t - b));
            if (Wide(promised) * scale < Wide(4) * (threshold - scale) * lo * lo)
                continue;
            require(0 < r && r <= W + H, "radius out of range");
            Box common{u - r, l + r, t - r, b + r};
            require(common.l <= common.u && common.b <= common.t, "inverted witness");
            I n1 = count_multiples(common.l, common.u, W);
            I n2 = count_multiples(common.l - W / 2, common.u - W / 2, W);
            I ny = count_multiples(common.b, common.t, H);
            require((Wide(n1) * m1 + Wide(n2) * m2) * ny >= promised, "missing witness atom");
            I mass = promised + bg.area(common);
            if (Wide(scale) * mass >= Wide(4) * threshold * r * r) {
                ++successes[j];
                covered += size;
                return;
            }
            I recover = 4 * r * r - (common.u - common.l) * (common.t - common.b);
            if (Wide(scale) * (mass + recover) >= Wide(4) * threshold * lo * lo)
                next |= 1 << j;
        }
        if (!depth || !next) {
            ++nmore;
            supplemental += size - overlap;
            skipped += size;
        } else {
            ++split;
            I x = (l + u) / 2, y = (b + t) / 2;
            require(l < x && x < u && b < y && y < t, "depth exceeds resolution");
            visit({l, x, b, y}, depth - 1, next, !overlap);
            visit({x, u, b, y}, depth - 1, next, !overlap);
            visit({l, x, y, t}, depth - 1, next, !overlap);
            visit({x, u, y, t}, depth - 1, next, !overlap);
        }
    }
};

int main(int argc, char **argv) {
    require(argc == 2, "expected path");
    ifstream in(argv[1]);
    I W, H, M, N, m1;
    require(bool(in >> W >> H >> M >> N >> m1), "bad header");
    require(W == 100000000 && H == 76343180 && M == 6428642373168800LL && N == 270922 &&
                m1 == 3986330677681563LL,
            "bad period");
    vector<Box> boxes(N);
    for (auto &a : boxes)
        require(bool(in >> a.l >> a.u >> a.b >> a.t), "bad rectangle");
    in >> ws;
    require(in.eof(), "trailing data");
    Background bg(W, H, boxes);
    Check r{bg, W, H, M, m1, 178501425};
    r.visit({0, W / 2, 0, H / 2}, 23);
    I n = r.nbase + r.nmore;
    for (I v : r.successes) {
        n += v;
        cout << v << " ";
    }
    require(3 * r.split + 1 == n && r.covered + r.skipped == W * H / 4, "partition");
    I P = M + 4 * (bg.base + r.supplemental);
    cout << "\nleaves " << n << " base " << r.nbase << " extra " << r.nmore << "\n";
    cout << "quarter areas " << bg.base << " " << r.supplemental << " mass " << P << "\n";
    require(P == 7634316599575140LL && P < W * H, "total");
    cout << "period " << W << " " << H << "\natom 0 0 " << m1 << "\natom " << W / 2 << " 0 "
         << M - m1 << "\nthreshold " << r.threshold << " " << scale << "\ncost " << P << "\n";
    cout << "counts " << n << " " << r.nbase << " " << r.nmore;
    for (I z : r.successes)
        cout << " " << z;
    cout << " " << bg.base << " " << r.supplemental << "\n";
    require(Wide(r.threshold) * W * H > Wide(178501457) * P, "bound");
    cout << "PASS  c2 > 1.78501457\n";
}
