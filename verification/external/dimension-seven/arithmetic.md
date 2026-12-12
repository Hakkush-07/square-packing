# Checking the two inequalities in dimension seven

The [packing theorem](../../../SquarePacking/HypercubePacking/Seven.lean#L39) assumes two finite covers. Lean proves that the starting cells cover the domains, each split covers its parent, and each accepted leaf gives the required inequality throughout the cell. The [runner](verify.sh) executes the two searches. The external part of the argument is that these programs actually visit both children of every split and evaluate the leaf comparisons conservatively.

## A common slope on each interval

[AllocationTest](../../../SquarePacking/HypercubePacking/Seven/Quadratic/Allocation.lean) requires, for each $X\in[0,1]$, one $B\ge0$ working for **every** $Y\in[0,1]$. With $r$ the polynomial in that file, the desired bound is

```math
X+B(1-X^2)+5\big[Y(1-r(X-Y))-BY^2\big]\le1.0077.
```

[allocation.cpp](allocation.cpp) divides $[0,1]$ into $N=32768$ equal closed intervals. For each $X$ interval $[l,h]$ it chooses $B=k/10000$ from an approximate tangent. Only the sign and range of $k$ and the subsequent inequalities matter. On a $Y$ interval $[b,c]$ the program tests

```math
h+B(1-l^2)+5\big[c(1-r(l-c))-Bb^2\big]\le1.0077.
```

This suffices because $r$ increases on $[-1,1]$, with endpoint values $r(-1)=.2656$ and $r(1)=.9636$. The recursive calls keep $k$ fixed, bisect $[b,c]$ and check both children. An unresolved interval of width $1/N$ fails. The integer comparison multiplies both sides by $10000N^5$. The code bounds $k$ by $10000N$, so even the sum of absolute term bounds is below $10^6 N^6<2^{127}$. Both the polynomial and the slope calculation use signed 128-bit intermediates.

[AllocationCover.lean](../../../SquarePacking/HypercubePacking/Seven/AllocationCover.lean) defines this signed integer comparison as `allocationLeaf` and requires a single $k$ for the entire tree above each first-coordinate interval. It proves the polynomial bounds and derives `AllocationTest` from these trees, including both endpoints of every interval.

## Two lower bounds on each simplex

For [SimplexTest](../../../SquarePacking/HypercubePacking/Seven/Bounds.lean) permute the nonnegative unit vector so $p_i=x_i^2$ decreases, placing the designated maximum first even in a tie. Put $a=x_0$, $s=\sqrt{1-p_0}$, $T=\sum_{i>0}x_i$, $m=\sum_{i>0}p_i^{3/2}$ and $\alpha=(1-\sqrt{p_0/7})/(1-p_0)$. Let $R$ be the sum of the fifteen smallest of the 21 products $p_i p_j$ with $i<j$. At most six ordered marks can remove at most six unordered pairs, so every Lean residual is at least $R$.

For each pair set $h_{ij}=p_i+p_j$ and $f_{ij}=\sqrt{p_i p_j/h_{ij}}$, taking zero at $h_{ij}=0$. After combining the two orders of each pair, [seven.cpp](seven.cpp) can discharge either branch by showing the corresponding expression nonnegative.

```math
\begin{aligned}
Q&=2-2a-(2-\sqrt2)T+\sqrt{12/7}\,as-\sqrt2\,\alpha m+R,\\
G&=2\sum_{i<j}h_{ij}f_{ij}-2(1.011)(a+T-1).
\end{aligned}
```

**Coverage.** Divide $p$ by $1-p_0$ to get $(t,q)$. The six tail coordinates form a decreasing probability vector and $q_1\le t\le5$. With $e_i$ uniform on the first $i$ tail coordinates, $q=\sum_i\lambda_i e_i$ where $\lambda_i=i(q_i-q_{i+1})$ and $q_7=0$.

The weighted average of $(1/i,e_i)$ has first coordinate $q_1=\sum_i\lambda_i/i$. Replace these points by $(5,e_i)$ in descending index order until the first coordinate reaches $t$. Only the last weight, at index $k$, may need to split. Normalizing each point to have sum one and reweighting by its original sum divided by $1+t$ gives a convex combination for $p$. The [six initial pieces](../../../SquarePacking/HypercubePacking/Seven/Simplex/Domain.lean) thus have vertices $u_1,\ldots,u_k,v_k,\ldots,v_6$, where $u_i=(1,i e_i)/(i+1)$ and $v_i=(5,e_i)/6$. Replacing either endpoint of a chosen edge by its midpoint gives two simplices covering the parent.

**Interpolation.** Let $\Delta$ denote the range at the seven vertices. Write $l_i,u_i'$ for the minimum and maximum of $x_i$ there and $e_i'=(u_i'-l_i)^2/(2(u_i'+l_i))$, taking zero for a zero denominator. The program accepts a leaf if $\min Q\ge E_Q$ or $\min G\ge E_G$, with each minimum taken separately over all seven vertices. The [interpolation proof](../../../SquarePacking/HypercubePacking/Seven/Simplex/Interpolation.lean) uses the following penalties.

```math
\begin{aligned}
E_Q&=e_0'+(1-1/\sqrt2)\sum_{i>0}e_i'
  +\tfrac14\sum_{i<j}\Delta p_i\Delta p_j+\tfrac{\sqrt2}4\Delta\alpha\Delta m,\\
E_G&=1.011\sum_i e_i'+\tfrac12\sum_{i<j}\Delta h_{ij}\Delta f_{ij}.
\end{aligned}
```

* For any barycentric weights, $e_i'$ bounds twice the gap of the square root above its chord. The covariance of any two vertex quantities is bounded in absolute value by one quarter of the product of their ranges, by bounding each variance about its range midpoint and applying Cauchy–Schwarz.
* Fix an arbitrary set $M$ of at most six marks. Lean interpolates the sum over all unmarked pairs, bounding its error by the penalty over all 21 products. At each vertex separately, the [fifteen smallest rounded lower bounds](../../../SquarePacking/HypercubePacking/Seven/SimplexCover.lean#L21) give a lower bound for that sum for **every** $M$. The selected fifteen can change from vertex to vertex.
* The function $as$ is concave. Both $m$ and $\alpha$ are nonnegative convex functions. For $\alpha$, the derivative at $z=p_0$ is $(1-(1+z)/(2\sqrt{7z}))/(1-z)^2$, increasing on $[1/7,5/6]$. Their product is bounded above by the product of their vertex averages, controlled by the same covariance bound.
* The function $uv/(u+v)$ is the minimum of $ur^2+v(1-r)^2$ over $0\le r\le1$. Thus $f_{ij}$ is concave. Since $h_{ij}$ is nonnegative and affine, the product is bounded below by the product of vertex averages.

**Rounding and termination.** Exact vertex coordinates have common denominator $2520\cdot2^{44}$, divisible by every initial denominator. Every midpoint is checked for divisibility and every vertex for ordering, sum and range. In particular the first coordinate is at least $1/7$, since the seven entries sum to one and it is largest. Depth 44 is a hard limit. Products and quotients of nonnegative interval endpoints round outwards at scale $S=10^9$. The ratio defining $f_{ij}$ increases in both inputs. Sorting lower bounds for the products gives a lower bound for $R$.

For a scaled radicand $b$, the floating-point square root only seeds an integer search proving $r^2\le bS<(r+1)^2$. The upper endpoint always uses $r+1$, even at zero. This keeps the chord denominator positive. Enlarging the root interval can only increase the penalty, since $(u-l)^2/(2(u+l))$ increases with $u$ and decreases with $l$ on $0\le l\le u$, with value zero at $(0,0)$.

Square comparisons fit in signed 64 bits since the seed and integer root are at most $2S$. Numerators for scaled divisions use signed 128 bits. The code rejects invalid division arguments and quotients above $100S$. Sums of at most 21 terms and the full tree count $6(2^{45}-1)$ fit in signed 64 bits. Each leaf must pass one of the two inequalities. The program also checks that twice the leaf count equals the number of visited nodes plus the number of initial pieces.

The allocation and simplex methods extend [H. Hosono’s dimension-six argument](https://github.com/wand125/square-packing/tree/7c3e68ec3fa770afd5f46cc501802ea65af34321/problems/cubes-n-dim/spectral). The [original MIT notice](Hosono-MIT-LICENSE) is retained.

## Cross-checking the inputs

[Export.lean](Export.lean) checks the allocation grid, slope cap, polynomial coefficients and leaf constants against [AllocationCover.lean](../../../SquarePacking/HypercubePacking/Seven/AllocationCover.lean). It proves that its rational coordinates equal [`Seven.roots`](../../../SquarePacking/HypercubePacking/Seven/Simplex/Domain.lean), checks the depth against `SimplexCover` and checks the scaled factor against both `G` and `quadraticError`. In [inputs.txt](inputs.txt), each piece lists seven vertices in order, one per row, with every entry multiplied by 2520. The header also records the C++ coordinate denominator, interval scale and scaled quadratic factor.

After building Lean, run both comparisons from the repository root.

```sh
set -o pipefail
dir=verification/external/dimension-seven
lake env lean --run "$dir/Export.lean" | diff -u "$dir/inputs.txt" -
"$dir/verify.sh"
```

The runner compares the two programs’ `--inputs` output with the same file before starting either traversal. The simplex program rescales its actual starting vertices and rejects any inexact division. This check detects input drift. The arithmetic and traversal of the C++ programs still require independent review.
