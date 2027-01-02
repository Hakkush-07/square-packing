# Opposite-wall chains at sides 17 through 26

[Certificates](README.md) · [Geometric proof](PROOF.md) · [Nine deletions](../../../docs/finite-square-packing.md#nine-deletions-from-a-square-grid)

This is a written argument using the coverage and point tests of the certificates.

Joost de Winter proved an opposite-wall chain result at [side 27](https://github.com/jlevy/squares/issues/1512) using [measures on the board and its internal grid lines](https://github.com/JoostdeWinter/square-packing/blob/7577cdc91669bc8c8fbb7403019f7b5c915b40e2/s720_proof/CHAINS.md). The measures in this package include nonlinear directional selectors and point masses. Here is an extension of the chain argument that accounts for both.

## Conclusion

For every integer $17\le k\le26$, every packing of $k^2-9$ unit squares in the **closed** square $[0,k]^2$ contains a chain of $k$ axis-parallel tiles joining two opposite walls. Each consecutive pair shares an edge segment of positive length. The chain is allowed to step sideways.

Call an axis-parallel tile upright. The horizontal graph has the upright tiles as vertices. An arc $i\to j$ means that the right edge of $i$ overlaps the left edge of $j$ in a segment of positive length. Its sources and targets are the tiles on the left and right walls. Use the analogous bottom-to-top convention for the vertical graph. A spanning path in either graph necessarily has $k$ vertices since the relevant coordinate advances by one on every arc.

## A general lemma

Suppose the line part of a selector measure is a finite sum of rows with bounded densities, as in [the definition of the measure](PROOF.md#2-the-measure), allowing their square-symmetry images. The other part consists of finitely many point atoms. Suppose each tilted unit square inside the open board claims weight at least $\theta>0$ even when point atoms are counted only at distance at least $\rho>0$ from the tile boundary on the inside. A packing of $n$ tiles in the closed board with no spanning path in either graph then satisfies

```math
n\theta\le M,
```

where $M$ is the total mass.

### Why the clearance hypothesis holds here

Take $\rho=2^{-40}$. In the [integer verifier](verify.cpp), each true coordinate of the centre differs from its computed corner value by less than four ticks of this size at a parameter corner. The coordinate is separately affine in the parameters, so its extrema occur at corners. The hull is padded by eight ticks at both ends and then rounded outward to fortieths. Translating the centre by any vector of norm at most one tick keeps it in the recorded rectangle with the same slope. Every point used to pay a deficit is certified for **all** centres in this rectangle. Such a point therefore has a disk of radius $\rho$ around it contained in the tile. The half-unit point test alone also gives a strict margin since $\sqrt{2}(11/32)<1/2-\rho$. Square symmetries preserve these margins.

At sides 17–19, 23 and 25 the rounded rectangle tests have the outward padding above. Sides 20–22 use half-unit points with the strict disk margin. [Corner reuse](PROOF.md#8-reusing-a-corner) and the [transfers to 24 and 26](PROOF.md#9-two-transfers-from-side-25) preserve the relevant point locations up to symmetries and keep at least their old weights. The equalities for $s(n)$ alone would not imply the chain result.

### Approximating the tiles

Keep the centres of all tilted tiles fixed and reduce their absolute tilt towards zero, choosing the change so that **each** coordinate half-width decreases by $\delta$. This works for all sufficiently small $\delta>0$ since $(\cos\alpha+\sin\alpha)/2$ increases strictly on $[0,\pi/4]$. Each tilted tile moves strictly inside the board. In particular this deals with vertex contacts on a horizontal or vertical supporting line.

For each upright tile $i$, write $x_i$ for its original left edge. Let $R$ consist of the vertices reachable from the left wall in the horizontal graph, including the sources. Assign the horizontal velocity

```math
a_i=\begin{cases}
x_i+1 & i\in R,\\
x_i+1-2k & i\notin R.
\end{cases}
```

This is strictly positive at the left wall and strictly negative at the right wall since there is no spanning path. On every arc $i\to j$ it satisfies $a_j-a_i\ge1$ since $x_j=x_i+1$ and no arc leaves $R$. Construct vertical velocities $b_i$ in the same way. Translate each upright tile by $\delta^2(a_i,b_i)$ and turn it by $\delta^3$ radians about its new centre. The increase of its half-widths is $O(\delta^3)$. Thus each tile lies strictly inside the board, and all positive-length contacts between upright tiles acquire a strict gap in the relevant coordinate.

These perturbed tiles need only be admissible individually. We will bound the weight they can claim in common as $\delta\to0$.

### Common claims

Consider two original tiles.

* If one is tilted and they are weakly separated by a horizontal or vertical line, their coordinate projections become strictly disjoint. The decrease of at least $\delta$ dominates the $O(\delta^2)$ motion of an upright tile. For two upright tiles a positive-length contact was handled by the velocities, and any pre-existing strict gap persists.
* For every remaining pair choose a separating normal $v$ with both coordinates nonzero. Such a normal exists by weak separation of the original tiles with disjoint interiors in the absence of an axis separation. For two upright tiles meeting only at a corner one can take a diagonal normal. The overlap length of the perturbed projection intervals on $v$ tends to zero. Along any row, $q(v)$ is affine in its row parameter with slope one of $\pm v_1,\pm v_2$, hence nonzero. The common claim on this row has mass tending to zero by bounded density. Summing over the finitely many rows preserves this conclusion.

A point atom counted for both perturbed tiles along a sequence $\delta\to0$ would lie at distance at least $\rho$ inside both original tiles by continuity. This contradicts disjoint interiors. Thus the total common weight for each pair tends to zero, including the atoms. At multiplicity $m$ the excess over a single count is at most $\binom{m}{2}$. Consequently

```math
n\theta\le \sum_i \text{weight counted for tile }i
            \le M+\sum_{i<j}\text{common weight for }i,j=M+o(1).
```

Taking the limit proves the lemma. Since each certificate gives $M/\theta<k^2-9$, the claimed chain follows.

## More tiles

For a packing of $n\ge k^2-9$ tiles let $p$ and $r$ be the maximum numbers of vertex-disjoint spanning paths within the horizontal and vertical graphs, respectively. The vertex form of the max-flow min-cut theorem, with unit vertex capacities including the boundary vertices, gives a set of $p$ vertices meeting all horizontal paths and a set of $r$ meeting all vertical paths. Delete the union. The remaining packing has no spanning path, so it has at most $k^2-10$ tiles by the lemma. Hence

```math
p+r\ge d,\qquad d=n-k^2+10.
```

In particular there are at least $\lceil d/2\rceil$ disjoint chains in some direction. One horizontal and one vertical chain share at most one tile. Indeed, along a horizontal chain the absolute change in the vertical coordinate between any two distinct tiles is strictly smaller than the horizontal change, and the reverse holds on a vertical chain. Selecting $d$ paths in total, still disjoint within each direction, thus gives at least $kd-\lfloor d^2/4\rfloor$ upright tiles.
