# Rational packings for the grid deficiency table

[Grid deficiency by side](../../../docs/grid-deficiency.md#values-and-bounds-by-grid-size) · [Verification guide](../../../docs/verification.md#grid-deficiency-tables)

## Checking the upper bounds

If $n$ unit squares fit strictly below side $k$, then $D(k)\le k^2-n$ and $c^\ast(k)\le k^2-n-1$. Run the offline check from the repository root with Python 3.10 or later.

```sh
python3 -IB verification/external/grid-deficiency/figure.py --check
```

The [table checker](figure.py) compares the finite bounds and report markers with the [side calculator](../interpolation/lower.py), including the entire gap up to the two-angle cutoffs for nine and ten deletions. It reads the count required by each row and passes its certificate to the [integer checker](../steps/verify.py). Each line encodes a center and an orientation in the [rational format](../steps/README.md#finite-inputs). The checker verifies the tile count, strict clearance at every wall and strict separation of every pair. With finitely many tiles the side can therefore decrease.

For the four [examples of bounds on the starting side](../../../docs/grid-deficiency.md#explicit-bounds-on-the-starting-side), the checker tests both adjacent integers for each floor or ceiling. For the [three-orientation bound](../../../SquarePacking/Deficiency/Thresholds/Three.lean#L17) it expands $(\sqrt r-675)^5$ as $a+b\sqrt r$ and checks the sign before squaring. All four comparisons use integers, including equality at $d=199$. The [proofs and inputs](../../../docs/verification.md#fixed-deletion-thresholds) justify the formulas.

The packings at sides 21 and 23 also give the [20- and 22-step bounds](../../../docs/grid-deficiency.md#twelve-steps-and-a-reusable-corner). Together with the packing at side 22 they give [the linear upper bound](../../../SquarePacking/Deficiency/Steps/Envelope.lean#L119) for every $k\ge21$.

| Side $k$ | Certificate | Upper bound on $c^\ast(k)$ | Original construction |
| ---: | ---: | ---: | --- |
| 9 | [72 tiles](data/72.txt) | 8 | [Ender Bailey](https://github.com/jlevy/squares/issues/1467) |
| 13 | [157 tiles](../steps/data/157.txt) | 11 | [Joost de Winter](https://squaremath.org/cases/157.html) |
| 18 | [308 tiles](../steps/data/308.txt) | 15 | [Evan Daniel](https://squaremath.org/cases/308.html) |
| 19 | [344 tiles](data/344.txt) | 16 | [Sergio Fernández Rubio (GeiserX)](https://squaremath.org/cases/344.html) |
| 20 | [382 tiles](data/382.txt) | 17 | [Sergio Fernández Rubio](https://squaremath.org/cases/382.html) |
| 21 | [423 tiles](../steps/data/423.txt) | 17 | [Sergio Fernández Rubio](https://squaremath.org/cases/423.html) |
| 22 | [465 tiles](data/465.txt) | 18 | [Sergio Fernández Rubio](https://squaremath.org/cases/465.html) |
| 23 | [510 tiles](data/510.txt) | 18 | [Sergio Fernández Rubio](https://squaremath.org/cases/510.html) |
| 24 | [556 tiles](data/556.txt) | 19 | [malyshevdanil](https://squaremath.org/cases/556.html) |
| 25 | [604 tiles](data/604.txt) | 20 | [Sergio Fernández Rubio](https://squaremath.org/cases/604.html) |
| 26 | [655 tiles](data/655.txt) | 20 | [Sergio Fernández Rubio](https://squaremath.org/atlas-data/meta.json) |

## Sources and reconstruction

### The packing below side nine

[Bailey’s rational certificate](https://github.com/ender-bailey/square-packing-results/blob/7780952924a220e965e23cc7fabf70193699a4f8/n072/n072.cert.json) gives the side $L$ and triples $(x,y,t)$ for the centers and half-angle tangents. For [the saved version](data/72.txt), multiply the centers by $9/L$ and retain the orientation. Round each entry of $10^6(9x/L,9y/L,t)$ to the nearest integer using exact rationals. The checker verifies strict clearance at side nine for this version. This suffices to rule out $K(9)=9$. [MIT license](LICENSE-bailey)

### Atlas data at sides 19 through 26

Credit for the atlas data goes to **Joshua Levy, the squares project (https://github.com/jlevy/squares)**. The seven [adapted atlas certificates](data/) use the regularized drawings in the [Squares Project atlas](https://squaremath.org/). They are distributed under [CC BY 4.0](../../../LICENSE-CC-BY-4.0). See the [upstream notice](../square-packing/licenses/SQUARES_PROJECT_LICENSE.txt). The Squares Project adjusted the 382-tile drawing with its grid procedure and regularized the other six with Evan Daniel’s regularizer. The existing [423-tile certificate](../steps/README.md#finite-inputs) was reconstructed separately.

[atlas.py](atlas.py) rounds the tangent of each half-angle to a multiple of $10^{-6}$, chooses separating axes and adjusts the centers by linear programming. It rounds the centers, then checks every pair with integer arithmetic, including pairs omitted from the optimization.

To repeat this optional search, save [meta.json](https://squaremath.org/atlas-data/meta.json) and [poses-325-1024.bin](https://squaremath.org/atlas-data/poses-325-1024.bin) together. With SciPy installed, run

```sh
python3 -IB verification/external/grid-deficiency/atlas.py /path/to/atlas-data --output /path/to/candidates
```

The script tests all eight layouts and writes the seven certificates used here. Omit `--output` to test without writing. New atlas versions or solver choices may give different coordinates. The saved certificates are sufficient for verification.

The two atlas files used for these reconstructions have the following SHA-256 digests.

```text
f2087764965c37714e474f4cef24700865f8e0e062e49332dbd8fe7ca75dfb72  meta.json
c74387307626c320d71a14c6f7142771b3cde4a231b2c06d9edaa720d14a1328  poses-325-1024.bin
```
