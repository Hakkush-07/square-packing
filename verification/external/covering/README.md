# Exact checks for covering measures

[Covering measures](../../../docs/covering-measures.md) · [Lean proofs](../../../SquarePacking/Covering.lean) · [Verification guide](../../../docs/verification.md#covering-measures)

Run the following from the repository root with Python 3.10 or later. The scripts use only the standard library.

```sh
python3 -IB verification/external/covering/lines.py
python3 -IB verification/external/covering/bands.py
python3 -IB verification/external/covering/sparse.py
```

## Line certificates

Each row also tests upright squares. The program finds a spacing $1/m$, checks the two [tilt conditions](../../../docs/covering-measures.md#choosing-the-line-spacing) and computes the mass on all $km-1$ interior lines for $k=2dm$. The last column gives the saving of that particular cover. More efficient covers may exist.

| Additional tilts | $d$ | $m$ | $k$ | Saving |
| --- | ---: | ---: | ---: | ---: |
| None | 1 | 1 | 2 | $4/3$ |
| Sines $5/13$ and $3/5$ | 10 | 65 | 1300 | $1690000/168999$ |
| $45^\circ$ | 10 | 41 | 820 | $672400/67239$ |
| $30^\circ$ and $45^\circ$ | 2 | 82 | 328 | $107584/53791$ |
| $45^\circ$ and a tilt with sine $1/100000$ | 3 | 17 | 102 | $10404/3467$ |
| $30^\circ$ | 5 | 15 | 150 | $22500/4499$ |

All squared sines are rational. For $y=m^2(1-s^2)$ and $z$ one of the integers bracketing $\sqrt y$, the first tilt condition reduces to

```math
h=y+z^2-\frac{s^2}{64d^2}\le2z\sqrt y.
```

If $h\le0$ the test passes immediately. Otherwise the program compares $h^2$ with $4z^2y$. This preserves the sign condition and avoids floating-point comparisons.

## Chord sums

The script recomputes the lengths in the [side-three diagram](../../../docs/assets/covering-lines.svg) and shifts the upright tile by $1/10$. Both vertical edges then lie on grid lines. Counting the closed edges gives six unit chords instead of five.

For a tilted tile the mass in one period is continuous and piecewise linear in the horizontal center. Its extrema occur among the four projected vertices modulo $1/m$. The script checks all four positions for five rational directions and $1\le m\le43$, giving 860 checks. Coincident breakpoints are retained.

The [general estimate](../../../SquarePacking/Covering/Certificate.lean#L90) and the [finite-list theorem](../../../SquarePacking/Covering/Obstruction.lean#L31) are proved in Lean independently of these examples.

## Wall schedules and bands

[`bands.py`](bands.py) checks the following parts of the [bounded-saving argument](../../../docs/covering-measures.md#bounded-savings).

| Test | What the script compares |
| --- | --- |
| 30 wall schedules | At $m=0,\ldots,24,32,48,64,96,128$, enclose each shortening $1-\sqrt{1-s^2}$ between consecutive multiples of $2^{-6m-72}$. Both endpoints of each quotient interval must give the same floor. The script bounds the remaining delay, total steps, start of the upright tail and mass lost. |
| 15 restricted schedules | For integer $q$ from 2 through selected values up to $2^{24}+1$, start each stage at the first permitted dyadic sine. Verify all step counts and the loss at depth $100q^2$. |
| 42 offset examples | Compute the mass of the line or strip cover for six offsets at each of seven cutoffs. Compare its saving with $(q+\alpha q^2)/64$. |
| 6 short boards | For $q=t^2$ and $\alpha=1/t$, check that the strip saving bound $L/4$ exceeds or equals $(t/40)(q+\alpha L)$. |
| 690 band samples | Evaluate the polynomial cutoff at rational points including transition endpoints and their reflections for one to ten scales in ratio $512$. Check nonnegativity, the telescoping sum and the support of the residual. |
| 540 phase shifts | Use six rational values of $\tan(\theta/2)$ and a measure with four atoms. Sum the two possible chords at each atom and compare the result with the difference of the two moving averages. The shifts include zero and positions with atoms at the endpoints. |

The [strip proof](../../../SquarePacking/Covering/Restricted/Strips.lean) establishes coverage for every legal tilt and center. These checks exercise exact examples. See the [verification guide](../../../docs/verification.md#covering-measures) for the analytic estimates still supplied by the paper.

## Common lists

To print the [nested list](../../../docs/covering-measures.md#a-nested-list-of-tilts) through a given integer side, supply that side to [`sparse.py`](sparse.py).

```sh
python3 -IB verification/external/covering/sparse.py --list 16
```

The output gives the first exponent producing each distinct sine magnitude $s$. Use both $\arcsin s$ and $-\arcsin s$ and add the upright orientation once. The program stores $a+b\sqrt2$ as two rational numbers, so it can identify repeated magnitudes exactly. The following counts describe this construction. For a specified target $C$ the shortest list may be much smaller. The [exact upright case](../../../docs/covering-measures.md#when-upright-tests-suffice) needs no extra angles when $C\ge 2N-1$.

| Maximum side $N$ | Levels used | Distinct nonzero tilts |
| ---: | ---: | ---: |
| 16 | 1 | 34 |
| 32 | 2 | 72 |
| 100 | 3 | 106 |
| 1000 | 6 | 216 |
| $10^6$ | 14 | 500 |
| $10^{12}$ | 23 | 820 |

Without `--list` the program checks the six table rows, 15 nested lists through $2^{4096}$, the two scale choices for 12 values of $p$ and the constants in the discrepancy sum. At depth $r=p^{94}$, the mass and error terms both decay as $p^{-2}$, giving the [line localization exponent](../../../docs/covering-measures.md#where-the-line-mass-must-lie) $1/47$. It also checks 910 digit displacements and 910 crossings, including endpoints. For an odd exponent $n$, it evaluates the floors involving $\sqrt{2^n}$ by integer square roots and verifies both inequalities after checking signs.

The [Lean proof](../../../SquarePacking/Covering/Sparse.lean) treats all horizons. The [weighted estimates](../../../SquarePacking/Covering/Sparse/Bounded.lean#L24) remain a manuscript input to the upper bound.
