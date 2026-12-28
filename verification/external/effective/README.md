# Effective deficiency

[Result](../../../docs/grid-deficiency.md#an-explicit-deletion-bound-for-every-grid) · [Paper](../../../papers/two-angle-thresholds-for-square-deficiency.pdf) · [Lean](../../../SquarePacking/Deficiency/Effective/Bound.lean) · [Checker](verify.py)

Run from the repository root with Python 3.10 or later. The checker uses only the standard library and runs in the [continuous checks](../../../.github/workflows/verify.yml).

```sh
python3 -IBu verification/external/effective/verify.py
lake build SquarePacking.Deficiency.Effective.Bound
```

## What the computation establishes

The paper argues that a packing of $k^2-d$ tiles strictly below side $k$ would satisfy specific real inequalities. The checker rules out solutions to the resulting scalar tests at the required scales. Lean makes the interface explicit in [Bound.lean](../../../SquarePacking/Deficiency/Effective/Bound.lean).

| Input | How it is used |
| --- | --- |
| `Eight` | For $2\le d\le8$, the proposed floor already requires $k\ge74$. We cite [asa.jp after Poojan Vachharajani](https://github.com/jlevy/squares/issues/1399) for $s(k^2-8)=k$ at $k\ge24$. See [the pinned theorem](https://github.com/asa20261224/squares-k2-minus-8/blob/c393827610a703c1f017c534c4a9905e49971070/lean/SqCover/Main.lean). This script does not replay that project. |
| `Reduction.levels` | Sections 1–9 derive the perimeter and chord inequalities for [Path](../../../SquarePacking/Deficiency/Effective/Levels.lean). Section 9b uses the same selected centers at both radii. |
| `Checks.nine` and `Checks.middle` | `two_levels` verifies the finite rate conditions for all $9\le d\le100$. |
| `Reduction.fourier` | Sections 10–21 derive the normalized energy and side inequalities in [Tail.Estimate](../../../SquarePacking/Deficiency/Effective/Tail.lean). |
| `Checks.tail` | `fourier` checks the triangle at $N_0=4.65$. Lean [extends this bound](../../../SquarePacking/Deficiency/Effective/Tail.lean#L101) to $d\ge101$. |

The two `Reduction` fields still rely on the paper. In particular, the checks of geometric constants do not establish the full charging, integration, transport or Fourier arguments for arbitrary packings. Lean proves the consequences of the listed inputs. Python does not add declarations or axioms to Lean.

## Geometric constants

Rows 0–3 of Section 1 supply $(u,T,D,H,R,K)$. The checker tests the separation inequalities, the three-contact bounds and the exposed arcs with outward enclosures. The one-dimensional meshes are described in Sections 3a and 4. The Fourier part also checks the local variation and character constants.

For the six-center estimate of Section 12, an angle at most $2\pi/7$ requires a **lower** bound on its cosine. Since $2\pi/7<44/49<1$, the sixth-degree Taylor lower bound at $44/49$ gives a value above $0.62$. The checker substitutes $0.62$ into the squared-distance upper bound at all four endpoint pairs of radii $0.5$ and $1.10$.

## Finite rate test

Write $B=KRd/2$, $A$ for the integral of the mean projection length up to $r$, and $Z$ for $r$ times that length at $r$. The checker covers $0\le Z\le A\le B$ in coordinates $A/B,Z/A$, including degenerate edges. It first tries the whole imbalance interval $[0,1]$, then the partition in Section 9a or 9b, then bisects the two coordinates.

For $d=9$ only, row 2 gives an additional cap on $A$ in row 0. The [interval-union identity](../../../SquarePacking/Deficiency/Effective/Projection.lean#L34) bounds projected length divided by radius for the same set of centers. Its [integrated form](../../../SquarePacking/Deficiency/Effective/Projection.lean#L94) gives $A/B\le4.375/4.97$ since $0.016\le0.017$ and $0.867\le0.8853$. Only cells strictly beyond the cap are excluded. All other coefficients use row 0.

| $d$ | Grid tested or multiplier $F$ | Row | $r$ | Subdivisions | Terminal cells |
| --- | --- | --- | --- | --- | --- |
| 9 | 4030 | 0 | 0.016 | 40 | 5710 |
| 10 | 5300 | 0 | 0.016 | 32 | 1933 |
| 11 | 6800 | 0 | 0.016 | 20 | 961 |
| 12 | 8400 | 0 | 0.016 | 20 | 991 |
| 13 | 10500 | 0 | 0.016 | 20 | 487 |
| 14–15 | $F=11.5$ | 0 | 0.016 | 16 | 473 |
| 16–17 | $F=10$ | 1 | 0.010 | 16 | 1679 |
| 18–26 | $F=9.5$ | 1 | 0.010 | 16 | 14136 |
| 27–33 | $F=9.5$ | 2 | 0.006 | 16 | 3850 |
| 34–70 | $F=9.5$ | 2 | 0.007 | 16 | 7969 |
| 71–100 | $F=9.5$ | 3 | 0.005 | 16 | 6414 |

For a multiplier the script computes $\lfloor Fd^{8/3}\rfloor$ by integer cube root and checks both neighboring cubes. The 44,603 terminal cells include those excluded by the nine-deletion cap. The program checks that every integer in the range occurs exactly once.

The [combined side calculator](../interpolation/README.md#calculate-a-lower-bound) reads the same inclusive cutoffs from `finite_cutoffs()` in [`verify.py`](verify.py). Given the geometric reduction and the rate test at a starting side, [`upper_of_rates`](../../../SquarePacking/Deficiency/Thresholds/Explicit.lean#L97) extends the result to every larger side.

**Rounding.** Square roots use integer square roots with denominator $10^9$. The rate test uses fixed point with denominator $10^{12}$. The script decreases the chord lower bound and increases every cost, the upper bound on $G=A-Z$ and the remaining budget. In the negative square in $Q$ it uses a lower bound for the positive part. It selects the largest certified rate among 23 trials at each right endpoint, subtracts one unit of fixed-point precision for strictness and rounds the reciprocal up. Only positive rates with a strict final comparison pass.

The [Lean summation proof](../../../SquarePacking/Deficiency/Effective/Budget.lean) partitions by spent perimeter. [The contradiction](../../../SquarePacking/Deficiency/Effective/Levels.lean#L148) uses the inequality before division by $G$, so $G=0$ is included. Increasing the grid size only increases the chord term. The proof does not use monotonicity of $c^\ast$.

## Fourier test

At $d\ge101$, $N=d^{1/3}>4.65$. The parameters of Section 22 are fixed. The normalized coefficient increases in each of $a,y,v$ over the simplex $a+y+v\le3.794$ with nonnegative coordinates. In mesh units the corner $(i+1,j+1,n-i-j)$ bounds the whole cell from above. The script rounds the radical up and accepts only bounds strictly below $9.5$. The 2,019 accepted cells cover the closed triangle. Lean proves monotonicity in the scale and the final integer comparison.
