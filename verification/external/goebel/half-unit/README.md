# Less than half a unit above the area bound

**For every integer $N\ge1948$, at most two orientations suffice for**

```math
s^{(2)}(N)<\sqrt N+\tfrac12.
```

One orientation can be prescribed to be upright. The other may depend on $N$.
See the [example and diagram](../../../../docs/goebel-packings.md#less-than-half-a-unit-above-the-area-bound).
The cutoff is sufficient. These certificates leave $1947=44^2+11$ unresolved.
The statement also holds without a restriction on the number of orientations.

## Reduction to finitely many layouts

Use [the existing theorem](../../../../SquarePacking/Finite/Goebel/Upper.lean) for $N\ge10000$.
For the remaining counts write $k=\lfloor\sqrt N\rfloor$, $j=N-k^2$.
A square grid suffices when $j=0$ or $j\ge k+1$. In the second case
$(k+1/2)^2<N$, so even the grid of side $k+1$ works.

For $1\le j\le k$, a base packing at side $m+h$ containing $m^2+e$ tiles
covers the requested count whenever

```math
m\le k,\qquad j\le e,\qquad (k+h-\tfrac12)^2<N .
```

Add $m$ upright tiles on the right and $m+1$ across the top to increase $m$
by one while preserving $h$ and $e$. Repeat until reaching $k$, then discard
any excess. This is the [upright extension](../../../../SquarePacking/Finite/Goebel/Composition.lean).
The quadratic test is strict and uses rational numbers throughout.

For $N=1948$, the fourteenth [ordinary strip record](strips.json) gives
$44^2+12$ tiles at side less than $44.63615289$. The first [end layout](ends.json)
gives $44^2+14$ tiles at side $44.64748009$. It covers $N=1949$ after
discarding a tile. The verifier checks both examples independently.

## Constructing the bases

The certificate uses 131 [ordinary strip layouts](strips.json) and 19
[layouts with individually chosen end tiles](ends.json). Both types use a
rational parameter $p$ with $c=(1-p^2)/(1+p^2)$ and $s=2p/(1+p^2)$.
The two directions of the tilted tiles are $(c,s)$ and $(-s,c)$.

**Ordinary strips.** Use [tilted rows](../../../../papers/tilted-rows-above-a-square-grid.tex)
of $n$ tiles with the upright columns at each end. Each record starts with
$10^{10}p$ and contains one or two rows of data
$[n,\ell,R,10^{10}u,10^{10}v]$. The maximum over the strips of

```math
nc+s-(n-1),\qquad ns+c+u+v+(R-1)/c-\ell
```

is the common offset $h$. Padding with upright tiles and, where needed,
turning the second strip by a quarter turn preserves the angle set.
The two strips can have different widths.

**Choosing the ends by matching.** A tilted stack occupies a unit interval
in the coordinate $z=cx+sy$. In a band of width $W$ and height $H=n-1+h$,
keep a central run of full $n$-tile stacks. Truncate the stacks nearer each
end and insert upright columns in the space that becomes available.

At each end, place an initial triangle of upright tiles on the floor.
Generate a family of candidate tilted tiles that do not overlap one another.
Generate a second family of disjoint upright tiles descending from the ceiling.
Join a pair of candidates by an edge if their interiors overlap. Each edge
joins the two different families. A maximum matching gives a maximum
independent set by the bipartite vertex cover theorem. This optimizes the
choice among the given candidates. The rest of the strip is fixed.

In [the end data](ends.json) a record gives $[k,10^8h,10^{12}p,n,A,B]$.
Each band description gives the number of central stacks, the two numbers
of candidate stacks at its ends and $10^{13}$ times the initial $z$ of the
central run. A null second band means that one band suffices.
[The generator](ends.py) spells out the coordinate rules. Correctness of
the theorem only needs the returned tiles to pass the separate geometry
and count checks. Optimality of the matching is unnecessary.

## Verification

From the repository root run

```sh
python3 -IB verification/external/goebel/half-unit/verify.py --tiles
lake build SquarePacking.Finite.Goebel.HalfUnit
```

[The verifier](verify.py) passes each assembled layout to the repository's
[exact geometry checker](../verify.py).
The checker rescales rational coordinates to integers, tests containment,
axis lengths, pairwise separation and the angle set, and with the option
above also checks each expanded unit tile against its neighbours.
Each tile can use its equivalent representative angle modulo a quarter turn.
The program checks 150 layouts and all 8,052 counts from 1,948 through 9,999.
Grids cover 4,059 counts and the strip certificates cover 3,993.

[The Lean proof](../../../../SquarePacking/Finite/Goebel/HalfUnit.lean) is conditional on the finite input
named **Certificates**. It handles the grids, extensions, passage to the
side bound and the infinite tail. The external Python computation supplies
the finite input. This is a hybrid proof.
