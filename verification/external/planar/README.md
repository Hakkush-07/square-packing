# Local geometry for three planar arguments

Run these from the repository root with Python 3.10 or later and the CI version of Z3.

```sh
python3 -m pip install z3-solver==4.15.4.0
python3 -IBu verification/external/planar/goebel.py
python3 -IBu verification/external/planar/contact.py
python3 -IBu verification/external/planar/slicing.py
lake build SquarePacking.Finite.Goebel.Motion SquarePacking.StripMeasure.Contact SquarePacking.WastedSpace.Slicing
```

The scripts use [the shared solver routine](../six-deletions/rules.py). Each implication has rational coefficients. Z3 must find its hypotheses satisfiable and its negation under those hypotheses unsatisfiable. A timeout or unknown answer fails the check. The finite incidence counts in the first script also use Python assertions.

Lean checks the general arguments. The trusted external steps are the solver, the scripts and the identification of their variables with the geometric coordinates described below. In particular, the scripts do not generate Lean terms or register axioms.

## Göbel packings

[Construction and motions](goebel.py) · [Selection](../../../SquarePacking/Finite/Goebel.lean) · [Rigidity](../../../SquarePacking/Finite/Goebel/Rigidity.lean) · [Counts and continuity](../../../SquarePacking/Finite/Goebel/Motion.lean)

Write $p=1/\sqrt2$, $S=a+1+bp$ and $M=\lfloor S\rfloor$. The checks use weak inequalities for containment and strict ones to separate interiors. Distinct integer indices differ by at least one. Relaxing each of the ordered cases to real indices also covers the integer case.

* **Base and layers.** The southwest cells have positive upper indices summing to at most $a+1$. Reflections give the other three corners. The four corner sums separate the central grid in the orthonormal coordinates $u=(x+y-S)p$, $v=(x-y)p$. At layer $k>0$, depth $t$ starts at zero on top and at one on the right. Both end at $M+k-1$. The previous board ends at $S+k-1$. The Lean sums count the staircases and the successive layers.
* **Selection.** Lean's $i,j$ count predecessors, so the southwest vertex is $(i+1,j+1)$ and $i+j+1=a$. The opposite vertex is $(S-j-1,S-i-1)$. Its first $j$ horizontal predecessors are reflected staircase cells. Predecessor $t\ge j$ is the right tile of layer $t-j+1$ at depth $i+t-j+1$. Exchange the axes for the column and negate the coordinates for the opposite elbow. The same isometries act on the moved tiles and box, preserving distances and disjoint interiors. The selected central row consists of the grid centres with fixed $v$. These are precisely the nominal centres in `Selection`. The local bound in Lean allows all other tiles to be discarded.
* **Equality at 65.** `arms_fixed` fixes the tilt and longitudinal coordinate on each arm. `central_fixed` does the same along the selected diagonal. The four admissible levels are $-2,-1,1,2$. Enumerating the rows and columns, then turning the board by a quarter-turn, fixes both coordinates on all 40 staircase tiles and 16 central tiles. Eight other central tiles get one coordinate and the tilt.
* **Motions.** For the middle row the script checks every shift $|z|\le p-1/2$. The only staircase vertices of depth five have odd coordinate difference. For the exceptional eight tiles, Lean gives continuity and strict decrease of $2+\sqrt2\cos t$ on $[0,\pi/4]$. The four sign choices in `eight` place the moving tiles in separate quadrants and check clearance from the fixed corner squares throughout the motion.

## The contact square

[Coordinates](contact.py) · [Cap integral and scores](../../../SquarePacking/StripMeasure/Contact.lean) · [Preprint, sections 2–4 and Appendix A](../../../papers/strip-measure.pdf)

For $a>3,b>2$, `small_parameter` supplies arbitrarily small admissible $t$. In the basis of the two incident edges the square is
$(2-0.9t+tu-v,u+tv)$ with $0\le u,v\le1$. The inverse coordinates in the script are multiplied by $1+t^2$.

The support check includes the upper and right supports and relaxes the possible positive integer indices of the point sets. Only $(1,0.9)$ and $(2,0.9)$ meet the square. The former is interior, the latter on $AB$. The two clipped line lengths are $1+t^2$ and $t$. At height $1+h$ the central rectangle cuts out width $(1+t^2)(1-h/t)$ for $0\le h\le t$ and zero above. Lean integrates this profile and bounds the score for any smaller area and chord lengths.

Both shrinkings use $f=1-t^2/4$ and retain a side strictly between $1$ and $1.01$. The concentric image uses the coefficient interval $[(1-f)/2,(1+f)/2]$. It retains the atom of weight $9/20$ and loses the boundary atom of weight $1/2$. By inclusion the area and line lengths can only decrease. The resulting score is at most $242551/250000<1$. The image about $A$ uses $[0,f]$. The boundary atom stays on $AB$ while $y=1$ cuts $BC$ and $CD$. This second image exhibits the missing edge incidence. The counterexample concerns the original scoring assertion. The rectangle bound in section 5 uses a separate measure.

## Six slicing directions

[Real checks](slicing.py) · [Local hypotheses](../../../SquarePacking/WastedSpace/Slicing/Sites.lean) · [Assembly](../../../SquarePacking/WastedSpace/Slicing/Pairs.lean) · [The two inequalities](../../../SquarePacking/WastedSpace/Slicing.lean)

This proof uses three perpendicular pairs of directions, starting at $0,\pi/6,\pi/3$. Lean proves the frame identities and supplies the separating projections, centre separation and containment. The external statements are `Slicing.Checks.pair` and `Slicing.Checks.third`. They concern at most three bodies, each an open tile or an open exterior half-plane. All arithmetic in the checks is over arbitrary real variables.

### Witnesses for a pair

For a tile of angle $\theta$ the label is $\min(|\cos\theta|,|\sin\theta|)$, the sine of the inclination. A wall has label zero. Write $\delta$ for the absolute difference of two labels. A pair interacts if some line meets the two regions at coordinates $x,x'$ with $16|x-x'|<\delta$. The check `frame` gives $|x-x'|<0.0443$. Adding the two tile radii gives a centre distance less than $1.46$. For a tile and wall, the normal distance of the centre from the wall is less than $0.752$. Two walls cannot interact.

For each of the six directions, the following choices supply the fields of `Witness`.

1. **Separator.** Normalize the separating normal $n$ supplied by [Projection](../../../SquarePacking/Finite/SevenDeletions/Projection.lean). Choose its sign so that the first tile projects below the second. Use the midpoint $b$ between the two supporting values. For a wall take its axial normal and boundary value. In scan coordinates the separator is $cx+sy=b$. The cut is $(b-sy)/c$. If $c=0$ the line cannot cross from one open region to the other.
2. **Peak centre.** For each tile let $\alpha_i$ be the smaller absolute component of $n$ in its local frame. Choose the supporting vertex facing the other body by the signs of those components and write $y_i$ for its transverse coordinate. For a wall use $\alpha_i=y_i=0$. Applying the change-of-axes check to a rotation and its inverse bounds the difference between a tile label and the label of $n$ by $\alpha_i$. Thus $0<\delta\le\alpha_1+\alpha_2$. Set $z=(\alpha_1 y_1+\alpha_2 y_2)/(\alpha_1+\alpha_2)$.
3. **Peak radius.** Take $r=(1/3+3c^2/4)/16$. The sum of the six radii is $17/64$. Each radius is positive.
4. **Band endpoints.** For two tiles intersect the transverse intervals of radius $0.34$ about their centres, using the larger left and smaller right endpoint. For a wall retain the tile interval only in the perpendicular scan. Use reversed endpoints elsewhere. Lean constructs the closed intervals, computes their lengths including the empty case, and orders the longitudinal samples. These samples are the projected tile centres or the exterior coordinates $-1,L+1$.

### Checking the inequalities

**Crossing.** The support deficit of a point in tile $i$ is at least $\alpha_i|y-y_i|$. This follows by projecting the two coordinate differences from its supporting vertex. The two deficits sum to at most $`|c|\,|x-x'|`$. For a wall a zero contribution suffices. The weighted mean gives $`\delta|y-z|\le |c|\,|x-x'|`$. Since $|c|\le16r$, `corrections` gives

```math
\delta\le \delta\max(0,1-|y-z|/r)+16|x-x'|.
```

**Width and probes.** A tile sample in the band is within $0.34$ of the centre, hence in its open tile. For two tiles the band length is $`(0.68-|\Delta y|)_+`$. The six sectors and their reversals cover every displacement of the centres. In its sector the absolute transverse displacements for the two bounding directions sum to at most $0.76$, so their bands alone have total length at least $0.60$. The perpendicular wall band has length $0.68$.

**Third body.** The projected centres of two distinct retained tiles differ by more than $0.73$ since the centres are at least one apart. No third retained centre can lie between two interacting ones at distance at most $1.46$. For a wall the nearest possible centre is at least $0.5$ from it, and the interacting centre is at most $0.752$ away. The opposite wall sample is beyond the board. Reflection covers the far wall.

### From local estimates to the board

[Variation](../../../SquarePacking/WastedSpace/Slicing/Variation.lean) and [Lines](../../../SquarePacking/WastedSpace/Slicing/Lines.lean) charge gaps and integrate the triangular peaks. The third-body check makes the sampled intervals disjoint in their interiors. Writing $\Lambda$ for the sum of interacting label differences, [Average](../../../SquarePacking/WastedSpace/Slicing/Average.lean) bounds the integrated total by
$3\Lambda/5\le V\le96E+17\Lambda/64$, hence $V\le173E$.

[Energy](../../../SquarePacking/WastedSpace/Slicing/Energy.lean) uses $\sin t\ge0.85t$ on the inclination range. Each perpendicular pair contributes at least $3.4\sqrt{\sum t_i^2}$. Thus the angular estimate holds with $17$ in place of $20$. The [periodic detector](../../../SquarePacking/WastedSpace/Slicing/Detector.lean) has primitive equal to distance to the nearest integer. Its contribution on each tile is at most $3t_i^2/4$. Combining the two estimates gives the appendix constants and, using integrality of the tile count, the $25/4$ bound for half-integer sides $k+1/2$ with $k\ge12750$.
