"""Specialize de Winter's pinned geometric routines to a periodic wall."""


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
