# Twelve steps and a reusable corner

[Results](../../../docs/grid-deficiency.md#twelve-steps-and-a-reusable-corner) · [Paper](../../../papers/twelve-steps-and-a-reusable-corner.pdf) · [Lean theorems](../../../SquarePacking/Deficiency/Steps/Envelope.lean)

From the repository root, run the following with Python 3.9 or later and `z3-solver==4.15.4.0`. The packing checks use only the standard library.

```sh
python3 -IBu verification/external/steps/geometry.py
python3 -IBu verification/external/steps/verify.py
python3 -IBu verification/external/grid-deficiency/figure.py --check
lake build SquarePacking.Deficiency.Steps.Envelope
lake build SquarePacking.Deficiency.Thresholds.Finite
```

Lean proves the constructions and deductions from explicit inputs. The scripts independently check those inputs. Their output is not imported as a Lean proof. The [workflow](../../../.github/workflows/verify.yml) runs all three scripts on every push and pull request.

## Geometric inputs

[geometry.py](geometry.py) asks Z3 to refute each negated inequality over the reals. A timeout, unknown answer or counterexample fails the check. There is no sampling of sizes or angles.

**Corner projections.** [CornerTest](../../../SquarePacking/Deficiency/Steps/Corner.lean#L31) takes an ordering property and a fact about side two. Let $a,b$ be a tile's two coordinate minima, $c,s$ the absolute cosine and sine, $R=(c+s)/2$ and $t=\min(c,s)$. Its centre is $(a+R,b+R)$. Reversing both tile axes preserves all projections, so the two signs of the sine suffice. The script uses the same [projection radius](../../../SquarePacking/Finite/SevenDeletions/Projection.lean) as Lean.

- The minimum of $x+y$ is $a+b+t$. Tiles hitting the open unit corner of a strict board have $0<a,b<1$.
- A nonnegative separating normal can be scaled to have coordinate sum one. The first tile extends past the projection of $(1,1)$ and the other meets the open corner. Negating a nonpositive normal reverses the roles.
- For opposite signs choose a unit normal $(u,-v)$ with $u,v>0$, reversing the order if needed. Relative to $(a,b)$ the upper projection is at least $u^2$ and at least $u-vt$. Reflection exchanges the two tilt signs and gives the lower bounds on the negative of the other tile's minimum projection.
- The script combines these inequalities with separation to force a gap of at least one between the two values of $a-b$. At most one tile can have minimum diagonal coordinate less than one. Lean [orders the tiles and opens the notch](../../../SquarePacking/Deficiency/Steps/Corner.lean#L224).
- For a tile strictly inside side two, the absolute centre offsets $X,Y$ from $(1,1)$ are below $1-R$. The checked inequality $c|X|+s|Y|<1/2$ applies also with the offsets exchanged. Thus the centre of the board is inside every such tile.

**Tilted column.** [ChainTest](../../../SquarePacking/Deficiency/Steps/Border.lean#L26) uses $k\ge2$, $0<d<1/8$, $s=d/(16k)$, $c>0$, $c^2+s^2=1$, $e=s^3$ and $b=1-(1-d)s/2$. The script checks the margin bounds and all four support comparisons for these parameters. Lean proves the disjoint projection bands for the actual tiles and derives clearance from the bottom row, new notch, shifted tile and top wall. The script also checks the support bounds directly in local tile coordinates.

The [single border and join](../../../SquarePacking/Deficiency/Steps/Join.lean) use the same column. The [overlap](../../../SquarePacking/Deficiency/Steps/Overlap.lean#L98) handles $t=r+1$ using the corner test alone. Lean [takes the minimum](../../../SquarePacking/Deficiency/Steps/Envelope.lean) and proves the sharp envelope gap without numerical certificates.

## Finite inputs

The first three layouts were reconstructed and numerically relaxed from the first figures on the linked Squares Project pages. The fourth uses the [grid deficiency certificate](../grid-deficiency/README.md#sources-and-reconstruction) adapted from Joshua Levy’s Squares Project atlas under [CC BY 4.0](../../../LICENSE-CC-BY-4.0). The table credits the original constructions. Each row needs only strict feasibility.

| Original construction | Certificate | Checked input | Consequence |
| --- | --- | --- | --- |
| [Joost de Winter](https://squaremath.org/cases/157.html) | [157 tiles](data/157.txt) | $P(13^-)\ge157$ | Increase at most $r$ for $r\ge12$ |
| [Evan Daniel](https://squaremath.org/cases/308.html) | [308 tiles](data/308.txt) | $P(18^-)\ge308$ | Increase at most $r-1$ for $r\ge17$ |
| [Sergio Fernández Rubio (GeiserX)](https://squaremath.org/cases/423.html) | [423 tiles](data/423.txt) | $P(21^-)\ge423$ | Increase at most $r-2$ for $r\ge20$ |
| [Sergio Fernández Rubio (GeiserX)](https://squaremath.org/cases/510.html) | [510 tiles](../grid-deficiency/data/510.txt) | $P(23^-)\ge510$ | Increase at most $r-3$ for $r\ge22$ |

Here $P(t^-)$ is the maximum count strictly below side $t$. The [22-step bound](../../../SquarePacking/Deficiency/Steps/Envelope.lean#L113) uses $D(23)=23^2-P(23^-)\le19$. Taking $t=23$ in the envelope gives $F(r+1)\le19+r+1-23=r-3$ whenever $r\ge22$.

The same four checks give [increments of the fixed deletion threshold](../../../docs/grid-deficiency.md#combining-last-failures). For $d,e\ge1$, a certificate with $D(t)\le e$ gives $K(d+e)\ge K(d)+t-1$ by [overlap](../../../SquarePacking/Deficiency/Thresholds/Propagation.lean#L73). Only `CornerTest` is needed for this step. For example, the 510-tile certificate gives [`nineteen_mul`](../../../SquarePacking/Deficiency/Thresholds/Finite.lean#L79), or $K(19j)\ge22j+2$ for $j\ge1$.

[verify.py](verify.py) checks all four rows. The [grid table check](../grid-deficiency/figure.py) also verifies the [465-tile packing](../grid-deficiency/data/465.txt) below side 22. This and the 423-tile packing cover the two initial cases of the [linear bound](../../../SquarePacking/Deficiency/Steps/Envelope.lean#L119) $c^\ast(k)\le k-4$ for $k\ge21$.

With $Q=10^6$, each line `x y p` gives centre $(x/Q,y/Q)$ and one unit axis

```math
\frac{(Q^2-p^2,2Qp)}{Q^2+p^2}.
```

The second axis is its quarter turn. [verify.py](verify.py) checks the line count, strict clearance from all four walls and strict separation of each pair along at least one of their four axes. It clears the positive denominators and compares integers throughout.
