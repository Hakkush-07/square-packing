# Local bounds for narrow rectangles

[Result](../../../results/square-packing.md#narrow-rectangles) · [Paper](../../../papers/unit-squares-in-strips-of-width-below-two.pdf) · [Lean statements](../../../SquarePacking/Finite/Narrow.lean) · [Exact checks](verify.py)

Run from the repository root with Python 3.10 or later.

```sh
lake build SquarePacking.Finite.Narrow
python3 -m pip install z3-solver==4.15.4.0
python3 -IBu verification/external/narrow/verify.py
python3 -IBu verification/external/narrow/examples.py --check
```

## Proof boundary

For $n=k+2$, [fits_iff](../../../SquarePacking/Finite/Narrow.lean#L30) is a criterion for actual packings in a rectangle. Lean [orders the squares and chooses separators](../../../SquarePacking/Finite/Narrow/Walk.lean), [sums the variation](../../../SquarePacking/Finite/Narrow/Variation.lean) and [handles odd counts](../../../SquarePacking/Finite/Narrow/Parity.lean). The [construction](../../../SquarePacking/Finite/Narrow/Construction.lean) and [unique minimizing slope](../../../SquarePacking/Finite/Narrow/Minimum.lean) have no external hypotheses.

The lower bound takes [LocalBounds](../../../SquarePacking/Finite/Narrow/Variation.lean#L20). The three fields use the [actual support radius](../../../SquarePacking/Finite/SevenDeletions/Projection.lean) of a single square. The Python program checks their algebraic cases with the shared [real-arithmetic routine](../six-deletions/rules.py). Each domain must be satisfiable and the search for a counterexample must return `unsat`. A timeout or unknown result fails the run. The correspondence below and the composition of the implications are checked by inspection. No solver output is imported as a Lean axiom.

## From a square to two slopes

Write $w=W/2$, $\alpha=1-w$, $c=\cos\theta$, $d=\sin\theta$. The function `support_sum` is twice the [tile cost](../../../SquarePacking/Finite/Narrow/Basic.lean) before subtracting $w\lvert a-b\rvert$. In particular, `endTile` checks the case $a=0$ directly for every unit vector and every real width.

For the other two fields, sort the absolute slopes as $s\le t$. Reflection and quarter turns reduce the orientation to the first quadrant and the slopes to $s,t$ or $s,-t$. Put $p=d/(1+c)$. Then

```math
(c,d)=\frac{(1-p^2,2p)}{1+p^2},\qquad 0\le p\le1.
```

The routine `candidates` ranges over this whole interval. Equal signs cost at least $1+\alpha(t-s)$. For opposite signs it checks the lower bound given by the minimum of $1+\alpha(s+t)$ and

```math
K(s,t)=
\begin{cases}
r_s+(1/r_s-w)(s+t), & st\le1,\\
((1+t)/r_t-w)(s+t), & st\ge1,
\end{cases}
\qquad r_y=\sqrt{1+y^2}.
```

The comparisons with radicals are squared after removing the common width term and clearing positive denominators. This bypasses the angular concavity argument in Section 2.

## Variation

Let $f(y)=\min(y,1/y)$ for positive $y$ and $f(0)=0$. Put $F(z)=\sqrt{z^2+2z}-wz$ and $R(X)=\min(1,F(X+1/X))$ for $X>0$, with $R(0)=1$. The target for `variation` is

```math
R(X)+\alpha\lvert f(s)-f(t)\rvert,\qquad
1\le W\le2,\qquad \max(f(s),f(t))\le X\le1.
```

The solver checks that $f$ is 1-Lipschitz and $R$ is nonincreasing. These facts treat the aligned and equal-sign cases, including $t=0$. Two calculations remain for $K$.

* If $st\ge1$, subtract $F(t+1/t)$. The remainder is $((1+t)/r_t-w)(s-1/t)$. The two factors dominate $\alpha$ and $\lvert f(s)-f(t)\rvert$ respectively.
* If $st\le1$ and $t>0$, set $v=f(t)$ and $Q(s)=K(s,t)+\alpha s$. Then $s\le v$ and $vt\le1$. The checked identity is

```math
Q(s)-Q(0)=s\left[2\alpha-\frac{s}{1+r_s}\left(\frac{s+t}{r_s}-1\right)\right].
```

Both factors of the product increase weakly up to $v$. If $Q(s)<Q(0)$ both are positive, giving $Q(v)\le Q(s)$. The endpoint checks give $Q(0),Q(v)\ge R(v)+\alpha v$. Subtracting $\alpha s$ proves the claim for every allowed $X$.

## Odd counts

For $2\sqrt2-1\le W\le23/12$, put $m=2\sqrt2-W$ and let $g(y)$ be $y-1$ up to one and $1-1/y$ thereafter. The target for `oddTile` is the smaller of

```math
1+\alpha\lvert f(s)-f(t)\rvert,\qquad
m+\alpha\lvert g(s)+g(t)\rvert .
```

The first bound already holds for equal signs and for the aligned candidate. If $s\le1\le t$, the two absolute values agree and $R(X)\ge m$. If $1\le s$, the large-product remainder gives the second bound. For $s\le t\le1$, the solver checks the first bound directly when $s\le1/2$. Otherwise the excess over the second bound increases weakly with $w$ and is affine in $t$. It suffices to check $w=\sqrt2-1/2$ and $t=s,1$. These checks use a positive real root of $z^2=2$.

## Illustrations and scope

[examples.py](examples.py) bisects the derivative equation, estimates the thresholds for 3 through 12 squares, and checks 174 placements at counts 3 through 60. It checks containment, all pairs of squares and the total height numerically. Use `--write` to regenerate the [SVG](../../../docs/assets/narrow-strips.svg) and both TikZ drawings in the [source](../../../papers/unit-squares-in-strips-of-width-below-two.tex). The numerical tests are independent of the proof.

The formal results concern feasibility, heights, strict improvement, the minimizing slope and open capacity. The classification of every optimal layout up to reflection and relabelling in the tilted regime is the separate argument in Section 7 of the paper.
