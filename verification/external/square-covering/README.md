# Square covering checks

[Results](../../../docs/square-covering.md) · [Proofs by claim](../../../docs/verification.md#square-covering) · [Lean library](../../../SquarePacking/SquareCovering.lean)

Lean proves the covering theorems independently. These programs test the arithmetic of individual pieces of the upper constructions. They sample rows and columns, so they cannot certify a complete cover, a whole range of parameters or a lower bound.

Run from the repository root with the Python standard library. Both programs require assertions and run in the [continuous checks](../../../.github/workflows/verify.yml).

```sh
python3 -IBu verification/external/square-covering/three_angles.py
python3 -IBu verification/external/square-covering/blocks.py
```

## Three orientations

[Three angles](three_angles.py) follows Appendix A of [*Covering a square with unit squares*](../../../papers/covering-a-square-with-unit-squares.pdf). At nine scales starting with $a=160$, it tries six initial widths, including widths just below, at and just above a rounding boundary. Each pair of pieces advances by $2R$. Since $zR=1$, removing two columns restores the starting width exactly.

The program brackets $q=\sqrt{2z+z^2}$ by rational endpoints. It checks selected [lower](../../../SquarePacking/SquareCovering/Construction/Lower.lean) and [upper](../../../SquarePacking/SquareCovering/Construction/Upper.lean) rows and columns, bounds both areas and compares the difference of two cut areas with the area in sheared coordinates. See the Lean [parameters](../../../SquarePacking/SquareCovering/Construction/Parameters.lean) and [reset](../../../SquarePacking/SquareCovering/Construction/Reset.lean).

## Movable cuts

[Blocks](blocks.py) uses rational slopes $q$ with rational $g=\sqrt{1+q^2}$. It compares horizontal and vertical slices of each piece. Near staircase changes it checks rows anchored at the wall as in the papers and rows starting at the step as in [Lean](../../../SquarePacking/SquareCovering/Profile/Block.lean). The outgoing slope need not give a rational square root. Integer square roots and comparisons of squares check both sides of the rounding rule, including an exact tie.

| Construction | Samples | What is checked |
| --- | --- | --- |
| [Order bounds](../../../papers/covering-a-square-with-unit-squares.pdf), Sections 2–4 | 540 shortened and 108 full blocks | The area lower bound, the [charge at nominal width](../../../SquarePacking/SquareCovering/Profile/Accounting.lean) and each full [reset](../../../SquarePacking/SquareCovering/Profile/Reset.lean) with both clearances, $10t$ in the paper and $q$ in [Lean](../../../SquarePacking/SquareCovering/Profile/Cuts.lean). |
| [Sharp coefficient](../../../papers/the-leading-cost-of-covering-a-square.pdf), Appendix C | 576 full blocks and resets | The [exact area and cancellation](../../../SquarePacking/SquareCovering/Sharp/Area.lean) with both wall denominators, the change in width reserve and the [height gained at reset](../../../SquarePacking/SquareCovering/Sharp/Reset.lean). |
