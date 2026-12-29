# Deficiency coefficients

[Results](../../../docs/grid-deficiency.md#deficiency-coefficients) · [Lower-bound manuscript](../../../papers/separating-the-two-directions-in-square-packing.pdf) · [Upper-bound manuscript](../../../papers/square-packing-just-below-an-integer.pdf) · [Lean](../../../SquarePacking/Deficiency/Coefficients/)

These checks concern the earlier $8.2172$ argument, the proposed $10.6564$ extension and a signed-block construction. The [sharp lower bound](../../../SquarePacking/Deficiency/WallSequence.lean#L66) is proved independently in Lean. The [exact grid limit](../../../docs/verification.md#the-limiting-grid-deficiency) uses Hosono’s upper estimate.

Run from the repository root. Both Python checks use only the standard library. They run in the [continuous checks](../../../.github/workflows/verify.yml).

```sh
python3 -IBu verification/external/coefficients/separated.py
python3 -IBu verification/external/coefficients/blocks.py
lake build SquarePacking.Deficiency.Coefficients SquarePacking.Deficiency.Asymptotics
```

## Lower bound

Sections 10–15 compare selected trajectories. In Section 13.1, $m_\ast=1$ bounds the secant increment by its largest derivative. For $m_\ast=2$, Appendix P shows that pairs with two appreciable tilts have negligible integrated difference. The remaining increments start at very small tilt, halving the leading cost in the upper estimate for phase gain. Section 14 then charges at least $4\sqrt{m_\ast|\Delta|}$ for a change of tilt $\Delta$.

| Geometric comparison | Elementary estimate in Section 18.1 | Recurrence in Sections 19–20 |
| --- | ---: | ---: |
| Without Appendix P | $7.37608900\ldots$ | $7.53522311\ldots$ |
| With Appendix P | $8.04368209\ldots$ | $8.21721907\ldots$ |

The entries are lower bounds for the liminf. The elementary route uses $c_0=\sqrt{3\sqrt{15}/250}$ and the recurrence uses $c_0=19794/100000$. In [Budget.lean](../../../SquarePacking/Deficiency/Coefficients/Budget.lean#L35), `Walls` is the squared four-wall inequality from Section 17, restricted to nonnegative right sides. Set $u=\sqrt A$ and $c=c_0/(2\sqrt{m_\ast})$. Lean optimizes over $u$ and proves the budget inequality and the resulting bound

```math
C^8\ge\left(\frac{128}{15}\right)^3\left(\frac{64}{5c}\right)^2.
```

[separated.py](separated.py) checks all four decimal intervals using rational arithmetic. It also computes a potential $F$ for the rounded paths. For $n=2048$, $a=19794$, $b=100000$, the integer price $C_k=a\lfloor\sqrt{kn^5}\rfloor$ rounds down. [Paths.lean](../../../SquarePacking/Deficiency/Coefficients/Paths.lean#L54) states the conditions on $F$ and proves the path bound by induction, including both the last positive step and the return to zero.

- Each step from $j$ to $k$ adds $2b(k^2-j^2)(n-k)+4bk-C_{k-j}$. Taking the maximum over all $j<k$ checks all incoming inequalities.
- The minimum terminal slack $C_k-4bk-F_k$ is **6,488,399,962 at $k=1440$**.
- The alternative recurrence uses $2bj^2(k-j)$ in place of the first term and adds $2bk^2(n-k)$ at termination. The two agree at every positive endpoint.

The checker covers the finite grid. The reduction from packings to the four-wall estimate, the comparison of traces in Appendix P, the passage to limits, the real-list reduction and randomized rounding remain manuscript arguments. Lean does not import the computed array.

## Middle angles

[Addendum](../../../papers/middle-angles-in-square-packing.pdf) · [Source](../../../papers/middle-angles-in-square-packing.tex) · [Charging.lean](../../../SquarePacking/Deficiency/Coefficients/Charging.lean) · [Middle.lean](../../../SquarePacking/Deficiency/Coefficients/Middle.lean)

The main result above uses $L+B+H\le4$ for the three ranges of tilt. The extension seeks $L'+2B'+H'\le4$ for modified costs. Sections C–E first control a persistent pair of staggered rows by the area of its two gaps. Sections F–G.2 account for the rest of the variation. In each scalar channel, $h$ below is the jump on the full edge between the two neighbors of a split.

| Situation | What pays for it |
| --- | --- |
| Ordinary split | The two squared overlap lengths weight the jumps. The excess is at most $h/8$ at the endpoint of the full edge. |
| Ordinary full edge | Its own charge is at most $h$. Two distinct endpoints together contribute at most $h/4$. |
| Increased normal charge | Long contacts pay directly. Short contacts contribute a vanishing error. A good transverse trajectory forces the perpendicular contacts to be full, excluding any split fee on this edge. |
| Marked split | Both pieces belong to one active slab. Count the trimmed area once, omit the normal high and middle contributions and bound the low terms by the cap allowance. |
| Perpendicular strips | Each derivative has complementary high weights. The window exclusions keep the extra middle and marked terms away from the intersection. |

Lean proves the [finite sum](../../../SquarePacking/Deficiency/Coefficients/Charging.lean#L49) given an injective assignment to endpoints and the rate restrictions, and the [slab inequality](../../../SquarePacking/Deficiency/Coefficients/Charging.lean#L102) given the midpoint and phase estimates. The assignment for actual tilings, exclusions, limiting comparison and column sampling are paper arguments. These are the outstanding geometric dependencies.

[`JointWalls`](../../../SquarePacking/Deficiency/Coefficients/Middle.lean) fixes $H'$ before the scale is chosen. It allows $L'$ and $B'$ to vary with the scale. The uniform bound $L'B'\le(4-H')^2/8$ suffices at every scale. Lean proves the resulting factor of eight in the eighth power and the exact conditional inequality. [separated.py](separated.py) checks the decimal intervals $10.43136510\ldots$ and $10.65641472\ldots$ for the elementary and recurrence versions. Both require Appendix P and the additional geometric comparison.

## Upper bound

[Hiroaki Hosono (wand125), Theorem 2](https://github.com/wand125/square-packing/blob/b4ed315701592dab2b5013aa07f6d749369dcd5d/problems/square-deficiency/PAPER.md) gives the leading coefficient with error $O(k^{7/20})$. The new construction aims at $O(k^{1/3})$.

[Blocks.lean](../../../SquarePacking/Deficiency/Coefficients/Blocks.lean) proves the row and column count for arbitrary parameters, the algebraic simplifications of the two area corrections, the stationary-slope identity and the minimum leading cost within this family. [blocks.py](blocks.py) tests **288 individual blocks with 11,232 tiles** using rational coordinates. It covers both signs, straight and truncated exits, and slack $\eta=0$ and $\eta=qd/2$.

The checker tests unit lengths, separating axes, roof and cut containment, intersections of edges with bends in the boundary and the tile count. It computes the polygon area independently by the shoelace formula. All examples have straight continuations below the starting row.

The full construction remains a paper proof. In particular the examples do not check the joining of successive cuts, merged lower rows or the cumulative rounding error. In Sections 6–7 there are $O(n^5)$ regular blocks with individual error $O(n^{11})$. The slope error at the stationary choice is quadratic, costing $O(n^{-8})$ per unit over length $O(n^{24})$. Both contributions are $O(n^{16})=O(k^{1/3})$ for the real scale $n=(k/18)^{1/48}$.

## Limit points

Lean proves the [closed interval of limit points](../../../SquarePacking/Deficiency/Asymptotics.lean#L58) independently of the two coefficient estimates and the checks in this directory. The [join](../../../SquarePacking/Deficiency/Coefficients/Join.lean#L52) controls upward steps. The [four-orientation construction](../../../SquarePacking/Deficiency/Asymptotics.lean#L23) gives $D(k)/k^{3/8}\le18000$ for $k\ge10^{32}$, supplying the hypothesis of the [interval argument](../../../SquarePacking/Deficiency/Coefficients/Limits.lean#L45).

Section 2 of [Square packing just below an integer](../../../papers/square-packing-just-below-an-integer.pdf) gives a sufficient condition for convergence. The dilation estimates in that argument remain open. The [limit theorem](../../../docs/grid-deficiency.md#the-limiting-grid-deficiency) establishes convergence by matching the two coefficients directly.
