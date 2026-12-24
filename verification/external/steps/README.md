# Twelve steps and a reusable corner

[Results](../../../results/square-packing.md#twelve-steps-and-a-reusable-corner) · [Paper](../../../papers/twelve-steps-and-a-reusable-corner.pdf) · [Lean theorems](../../../SquarePacking/Deficiency/Steps/Envelope.lean)

From the repository root, run the following with Python 3 and `z3-solver==4.15.4.0`. The packing check uses only the standard library.

```sh
python3 -IBu verification/external/steps/geometry.py
python3 -IBu verification/external/steps/verify.py
lake build SquarePacking.Deficiency.Steps.Envelope
```

Lean proves the constructions and deductions from explicit inputs. The scripts independently check those inputs. Their output is not imported as a Lean proof. The [workflow](../../../.github/workflows/verify.yml) runs both scripts on every push and pull request.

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

Each file contains rational perturbations of a layout reconstructed and numerically relaxed from the first figure on the linked Squares Project page. The attribution is for the original construction. No optimality claim is needed.

| Original construction | Certificate | Checked input | Consequence |
| --- | --- | --- | --- |
| [Joost de Winter](https://squaremath.org/cases/157.html) | [157 tiles](data/157.txt) | $M(13)\ge157$ | Increase at most $r$ for $r\ge12$ |
| [Evan Daniel](https://squaremath.org/cases/308.html) | [308 tiles](data/308.txt) | $M(18)\ge308$ | Increase at most $r-1$ for $r\ge17$ |
| [Sergio Fernández Rubio (GeiserX)](https://squaremath.org/cases/423.html) | [423 tiles](data/423.txt) | $M(21)\ge423$ | Increase at most $r-2$ for $r\ge20$ |

With $Q=10^6$, each line `x y p` gives centre $(x/Q,y/Q)$ and one unit axis

```math
\frac{(Q^2-p^2,2Qp)}{Q^2+p^2}.
```

The second axis is its quarter turn. [verify.py](verify.py) checks the line count, strict clearance from all four walls and strict separation of each pair along at least one of their four axes. It clears the positive denominators and compares integers throughout.
