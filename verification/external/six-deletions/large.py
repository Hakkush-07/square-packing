"""Specialize de Winter's pinned geometric routines to a periodic wall."""


def instrument(source, output):
    """Check the endpoint contracts in both unmodified and specialized routines."""
    code = source.read_text()

    def after(marker, check):
        nonlocal code
        assert code.count(marker) == 1, marker
        code = code.replace(marker, marker + "\n" + check)

    after("R[i] = cdiv(W(G) * G * (D + j), 2 * D * s[i]);", """
            bounds::level(D, j, s[i], w[i], r[i]);
            assert(W(2) * R[i] * D * s[i] >= W(G) * G * (D + j));""")
    after("I B = p.w[i] - y.z + (z >= 0 ? I(W(z) * p.f[i] / G) : fdiv(z * D, t));",
          "    bounds::reach(D, p.t[0], p.t[1], t, p.s[i], p.w[i], h-y.q, y.z, min(A,B));")
    after("B[i][j] = b;", """
            bounds::marginal(D, p.t[i], p.delta, p.s[i], x.a[j].q, x.a[j].z, x.hi, b);""")
    after("I cut = I(W(G) * G * (G + s - cdiv(b.b * G, D)) / (2 * s * (G + s)));",
          "        bounds::wall(D, b.b, s, cut);")
    after("Params(I a, I b) : t{a, b}, delta(b - a) {",
          "        assert(0 <= a && a < b && b <= D);")
    after("static I check(const Box &b, I T, int &maxd) {",
          "    static_assert(G == bounds::G && D == (1 << 24) && P == 58 * E);")
    output.write_text('#include "bounds.hpp"\n' + code)


def specialize(source, output):
    code = source.read_text().split("static int verify(")[0]

    def replace(old, new):
        nonlocal code
        assert code.count(old) == 1, old
        code = code.replace(old, new)

    # In the three-period window, only the lower patch boundary can be seen.
    replace("patch(sums, p, x, y);",
            "if (y.hi + p.R[1] > P) marginal(sums, p, y, true);")
    replace("min(x.lo, y.lo) - p.R[1] >= P && max(x.hi, y.hi) + p.R[1] <= Q",
            "y.lo - p.R[1] >= P - G/40")
    replace("b.depth >= 46 || nodes > 1000000", "b.depth >= 68 || nodes > 30000000")
    replace("I wx = width(b.x), wy = width(b.y);", """
    auto extent = [&](Band z) {
        return max(high(z.b, b.b) - low(z.a, b.b), high(z.b, b.a) - low(z.a, b.a));
    };
    I wx = extent(b.x), wy = extent(b.y);""")
    replace("return {{{x, 0}, {x, H}}, {{x, H}, {x + E, -H}}, {{x + E, -H}, {x + E, 0}}};", """
    vector<Band> v;
    for (int j = 0; j < 5; j++) v.push_back({{x, j*E}, {x, (j+1)*E}});
    v.push_back({{x, H}, {x+E, -H}});
    for (int j = -5; j < 0; j++) v.push_back({{x+E, j*E}, {x+E, (j+1)*E}});
    return v;""")
    # The original assertion describes a whole board. Here the input consists
    # of three copies of the corrected wall, including the last vertical line.
    replace("assert(total == (k == 15 ? 103646837526LL : k == 13 ? 80446835198LL : 68881656694LL));",
            "assert(total == 3 * 58 * E + accumulate(val[90], val[90] + 58, 0LL));")
    code = code[:code.index("static bool root(")] + code[code.index("static void add("):]
    code = "// Modified to test the corrected periodic wall. See large.py.\n#include <numeric>\n" + code
    output.write_text(code + DRIVER)


DRIVER = r"""
int main(int argc, char **argv) {
    assert(argc == 4);
    const int lo = atoi(argv[2]), hi = atoi(argv[3]);
    assert(5 <= lo && lo < hi && hi <= 65);
    load(argv[1], 15);
    const I ticks[] = {D/512, D/16, D/8, D/4, D/2, D};
    I cases = 0, work = 0, parts = 0;
    int depth = 0;
    for (int y = lo; y < hi; y++)
        for (int x = 70; x < 80; x++)
            for (int k = 0; k < 5; k++) {
                I lb = G;
                nodes = 0;
                for (auto X : bands(x, k == 0))
                    for (auto Y : bands(y, k == 0)) {
                        if (!prove({X, Y, ticks[k], ticks[k+1], 0}, G, lb, depth) || lb < G)
                            return 1;
                        parts++;
                    }
                work += nodes;
                cases++;
            }
    assert(cases == 50 * (hi-lo) && parts == 1250 * (hi-lo));
    cout << "PASS large [" << lo << "," << hi << ") roots " << cases << " parts " << parts
         << " nodes " << work << " depth " << depth << endl;
}
"""
