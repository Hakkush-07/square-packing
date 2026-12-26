# Tilted rows above a square grid

[Results and diagrams](../../../docs/adding-squares.md#tilted-rows-below-three-fifths) · [Paper](../../../papers/tilted-rows-above-a-square-grid.pdf) · [Lean proofs](../../../SquarePacking/Finite/TiltedRows/)

Run these commands from the repository root. Only `arithmetic.py` needs an external package. CI uses `z3-solver==4.15.4.0`.

```sh
python3 -IBu verification/external/tilted-rows/certificates.py
python3 -IBu verification/external/tilted-rows/arithmetic.py
python3 -IBu verification/external/tilted-rows/layouts.py --test
python3 -IBu verification/external/tilted-rows/figures.py --check
```

## From a strip to a whole family

The [strip lemma](../../../SquarePacking/Finite/TiltedRows/Strip.lean#L146) packs $R$ tilted rows of $N$ unit squares and upright columns at both ends. A strip of nominal width $b=N-1$ and length $q$ has **gain** equal to its count minus $bq$. [Padding](../../../SquarePacking/Finite/TiltedRows/Join.lean#L21) by upright rows preserves the gain. The [quarter turn](../../../SquarePacking/Finite/TiltedRows/Join.lean#L43) adds two gains while preserving the allowed angles.

[certificates.py](certificates.py) verifies the finite inputs to [Recipe](../../../SquarePacking/Finite/TiltedRows/Repeat.lean#L23) and [Pair](../../../SquarePacking/Finite/TiltedRows/Repeat.lean#L48). For cotangent $m$ put $D=\sqrt{m^2+1}$, $c=m/D$, $\sigma=1/D$ and $w=(mN+1)/D$. An entry $(q,R,i,j)$ has lifts $u=i/m-N/D$ and $v=j/m-N/D$. It must satisfy $q$ at most the available length, $R\ge1$, $i,j\ge N$, $Nc\ge b$, $w\le b+h$ and

```math
i+j+RD\le m(q+h)+w,\qquad
e=NR+\sum_{t=1}^{b}\left(\left\lfloor\frac{i-t}{m}\right\rfloor+
                         \left\lfloor\frac{j-t}{m}\right\rfloor\right)-bq.
```

The height test is the inequality for `room` after clearing denominators. In each column $u+(Nc-t)\sigma/c=(i-t)/m$, so the floors agree with `cap`. The checker compares integer multiples of $D$ by integer square roots and checks the selected entries again after maximizing the gain.

| Result | External data | Lean deduction |
| --- | --- | --- |
| $\lfloor k/4\rfloor$ with slope $1/3$ | Four strips, $47\le k\le62$, $h=43/\sqrt{10}-13$ | [quarter](../../../SquarePacking/Finite/TiltedRows/Repeat.lean#L89) with period 16 |
| $\lfloor k/2\rfloor$ with slope $1/5$ | Four strips and a ten-step extension give $165\le k\le206$, $h=(121\sqrt{26}-614)/5$ | [half](../../../SquarePacking/Finite/TiltedRows/Repeat.lean#L104) with period 42 |
| [13 parameter choices](../../../papers/tilted-rows-above-a-square-grid.pdf#page=4) | Test each $K\le k<L$ separately. Then check one full period $L\le k<L+T$ with common $m$. | [join](../../../SquarePacking/Finite/TiltedRows/Join.lean#L43) for the initial cases and [family](../../../SquarePacking/Finite/TiltedRows/Repeat.lean#L70) thereafter |

For the table, each strip uses the standard offset $h_m=w-b$, padded to the larger offset for a mixed pair. A mixed pair uses at most three orientations including upright. The common slope $1/5$ starts at 173 with the standard offset. The extra height in the second row above brings it down to 165. Each repeat increases both lengths by $T$ and inserts $T-1$ tilted rows in each strip. The script checks $(T-1)D\le mT$ and $2(T-N)\ge\alpha T$. Lean proves the step and induction for an arbitrary number of repeats.

## Averaging and waste

Lean [averages the end columns](../../../SquarePacking/Finite/TiltedRows/Average.lean#L36) and [perturbs the tilt](../../../SquarePacking/Finite/TiltedRows/Envelope.lean#L105) to make the side strictly smaller than $k+3/5$.

- [arithmetic.py](arithmetic.py) checks [WidthCheck](../../../SquarePacking/Finite/TiltedRows/Envelope.lean#L120) by splitting the cost estimate into polynomial inequalities. For $x^3=5k$ it allows every real $N$ within $1/2$ of $x^2/5+2x/3$, including the rounded integer. Each negation must give `unsat`. It also checks the closed formula through $46$ against gain zero or six, and the separate averaging examples with $N=23,220$.
- [certificates.py](certificates.py) checks the gain-six strip for $35\le k\le46$. For [SmallBoards](../../../SquarePacking/Finite/TiltedRows/Envelope.lean#L139) it uses the upright grid through $36$, one strip through $46$, and a common cotangent in $\lbrace3,4,5,6\rbrace$ for each $47\le k\le511$. It verifies $(30k+9-25e)^3<10^6k^2$ for the selected gain $e$.
- [closed_bound](../../../SquarePacking/Finite/TiltedRows/Envelope.lean#L129) covers $k\ge47$ given the width check. [waste](../../../SquarePacking/Finite/TiltedRows/Envelope.lean#L146) uses both inputs to prove $W^{(2)}(k+3/5)<4k^{2/3}$ for every positive integer $k$.

These are hybrid proofs. The external inputs remain explicit hypotheses in Lean.

## Exact coordinates

[layouts.py](layouts.py) checks **all 2,127 squares at 46** directly. This is the case with overlapping strip boxes. The ordinary join starts at 47. The tests also check six reflected and six common-angle boards including the starting examples, three half-coefficient boards and the cap transitions. All wall and separating-axis comparisons use integers in a quadratic field. Cells of side two restrict each search to neighbouring cells, since each tile projects to length at most $\sqrt2$ on either coordinate axis.

```sh
python3 -IB verification/external/tilted-rows/layouts.py 46
python3 -IB verification/external/tilted-rows/layouts.py 47 --csv /tmp/tilted-47.csv
python3 -IB verification/external/tilted-rows/layouts.py 165 --half
```

A CSV path must be new. Each coordinate is $(a+b\sqrt M)/d$ from its two integer columns. The program prints $M$ and $d$, which are $10,60$ for the quarter family and $26,260$ for the half family. Multiply `tilt_sign` by $\arctan(1/m)$ to recover the orientation. For the reflected variant at $k\ge47$, pass `--reflected`.

[figures.py](figures.py) writes [the comparison](../../../docs/assets/tilted-rows.svg) and [the strip](../../../docs/assets/tilted-row-strip.svg) when run without `--check`. Rounding is confined to the illustrations.
