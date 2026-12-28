# A four-orientation packing at side 1,572,864.5

[Orientations and tilt](../../../../docs/orientations.md#a-finite-packing-with-four-orientations) · [Verification guide](../../../../docs/verification.md#orientations-and-tilt) · [Checker](verify.py)

This certificate gives a packing of **2,473,902,629,914 unit squares**. Its waste is $421785/4$, so $W^{(4)}(3145729/2)\le421785/4$. The claim concerns one board. Optimality and asymptotic constants remain outside its scope.

Run from the repository root with Python 3.10 or later, using only the standard library.

```sh
python3 -IBu verification/external/orientations/four-angle/verify.py
```

The checker decodes one wall at a time in memory. It stops on a failed geometric test or an unexpected count. No candidate generator or temporary array files are needed.

```text
wall0.xz: 3179005 tiles, 12635288 nearby pairs, 3246616 across pieces
wall1.xz: 3179072 tiles, 12635548 nearby pairs, 3246802 across pieces
Verified 2473902629914 tiles at side 3145729/2 with waste 421785/4
```

## Reconstructing the board

Set $L=3145729/2$, $B=1556224$ and $h=L-B=33281/2$. Place a $B\times B$ upright grid in the lower left. Fill the top with a band of length $L$ and height $h$. A second band of length $B$ and height $h$ fits to the right of the grid under the map $(x,y)\mapsto(L-y,x)$. Their interiors are disjoint. Quarter turns preserve all orientations modulo a right angle.

| Band | Length $\ell$ | Stacks $J$ | Tiles in one end wall $q$ |
| --- | ---: | ---: | ---: |
| Top · [wall0.xz](wall0.xz) | 1,572,864.5 | 1,572,432 | 3,179,005 |
| Right · [wall1.xz](wall1.xz) | 1,556,224 | 1,555,792 | 3,179,072 |

Each stack contains $n=16641$ tiles. Each band uses two copies of its wall, so the count is $B^2+\sum (Jn+2q)$. The grid alone accounts for 2,421,833,138,176 tiles. The stacks contribute 52,056,775,584 and the four ends contribute 12,716,154.

### Separating the stacks and ends

Put $m=128$, $t=1/m$, $D=\sqrt{1+t^2}$ and $X=x-ty$. Choose $w=(\ell-th-JD)/2$. The stored wall lies in $0\le y\le h$, $x\ge0$, $X\le w$. A half-turn $(x,y)\mapsto(\ell-x,h-y)$ gives the opposite wall in $X\ge w+JD$. The checker verifies $w>0$.

For $0\le i<J$, start stack $i$ at $(X,y)=(w+iD,t/D)$ and use edge vectors $(1,-t)/D$ and $(t,1)/D$. Place $n$ consecutive squares along the second vector. The first vector increases $X$ by $D$, the second keeps $X$ constant. This places each stack in its own strip between the two walls. Its vertical range is $[0,(n+t)/D]$. The checker verifies the height constraint in integers,

```math
(2mn+2)^2\le (2h)^2(m^2+1).
```

These inequalities cover all joins between the grid, bands, stacks and end walls without enumerating the grid or stacks.

## Checking a stored wall

Each XZ stream holds four consecutive columns of $q$ signed little-endian 64-bit differences. Sum each column from zero to obtain the two center coordinates in ticks of $1/T$ with $T=10^8$, a zero-based direction index and a piece label. The labels only count pairs from different pieces. Every pair undergoes the same test regardless of label.

Normalize the following vectors to unit length, in index order, and use a quarter turn for each second edge.

```math
(1,0),\quad (128,-1),\quad (10^8,12573795),\quad (10^8,11792545).
```

The saved centers and integer directions define the exact packing. All sums, products, squares and roots in the checker use Python integers. Fixed-width fields are used only to store the data.

### Containment

For an integer direction $a$, write $a^\perp$ for its quarter turn. The half-width of the tile along a normal $u$, in doubled ticks, is

```math
\frac{T}{\lVert a\rVert}\bigl(\lvert a\cdot u\rvert+\lvert a^\perp\cdot u\rvert\bigr).
```

Round up using integer square roots. The coordinate axes give equal half-widths for the left, top and bottom tests. For the sloping face use $u=(m,-1)$ and round down the available bound $2Tmw=T(m\ell-h-J\sqrt{m^2+1})$. These rounding directions can only make acceptance harder.

### Separation

Partition centers into horizontal strips of height $3/2$ and sort each strip by horizontal coordinate. For each center, check earlier centers in its strip and all centers in the preceding strip whose two coordinate differences are at most $3/2$ in absolute value. More distant pairs cannot overlap because the sum of two circumradii is $\sqrt2<3/2$.

Let $z$ be the difference of centers in ticks, and $a,b$ the integer directions. Set $u=a\cdot a$, $v=b\cdot b$, $k=\lvert a\cdot b\rvert+\lvert a^\perp\cdot b\rvert$ and $p=\max(\lvert a\cdot z\rvert,\lvert a^\perp\cdot z\rvert)$. The projections separate on one of the first tile's axes exactly when

```math
2p\ge T\left(\sqrt u+\frac{k}{\sqrt v}\right)
\quad\Longleftrightarrow\quad
4vp^2\ge T^2(uv+k^2)+\left\lceil\sqrt{4T^4k^2uv}\right\rceil .
```

The left side after squaring is integral, so the ceiling preserves equality. The checker precomputes the least admissible integer $p$ for each ordered pair of directions. If the first test fails it tries the other tile's axes. A shared boundary is allowed. A pair with no separating axis fails the certificate.
