# Optional proof generators

The [side-three scripts](seventeen/) produce witnesses for the 19- and 17-cube arguments. Run the [external verifiers](../../docs/verification.md#side-three) on the committed data. Regeneration is optional and overwrites the listed files. Lean checks the resolution traces directly.

Run the desired commands from the repository root with Python 3.10 or newer. The first three generators use the standard library.

```sh
python3 verification/generators/seventeen/seventeen_orientation.py
python3 verification/generators/seventeen/seventeen_triangle.py
python3 verification/generators/seventeen/seventeen_oblique.py
```

The next three use NumPy and SciPy for the search. The face and segment scripts import helpers from `seventeen_transverse.py`.

```sh
python3 verification/generators/seventeen/seventeen_transverse.py
python3 verification/generators/seventeen/seventeen_face.py
python3 verification/generators/seventeen/seventeen_segments.py
```

The resolution traces use the project's Lean toolchain and its bundled CaDiCaL solver. Build the input clauses before running the generator.

```sh
lake build SquarePacking.CubePacking.Seventeen.Rules
lake env python3 verification/generators/seventeen/seventeen.py
```

The five subdivision witnesses live in [side-three-covers](../external/side-three-covers/). The oblique generator writes data modules and the resolution generator writes two traces under [CubePacking](../../SquarePacking/CubePacking/).

| Generator | Output | Used for |
| --- | --- | --- |
| `seventeen_orientation.py` | `orientation.txt` | 19 and 17 cubes |
| `seventeen_triangle.py` | `triangle.txt` | 17 cubes |
| `seventeen_oblique.py` | `SideThree/Patch/Oblique/{Positive,Negative,Ordered,Plus,Minus}.lean` | 17 cubes. The extended estimate uses `Plus` and `Minus` for 17 only. |
| `seventeen_transverse.py` | `transverse.txt` | 17 cubes |
| `seventeen_face.py` | `face.txt` | 17 cubes |
| `seventeen_segments.py` | `segments.txt` | 17 cubes |
| `seventeen.py` | `Seventeen/Five.trace` and `Seventeen/Six.trace` | 17 cubes |

The orientation and triangle files share a [binary subdivision checker](../../SquarePacking/Verification/Subdivision.lean). Each supplies terminal tests and rules for splitting boxes. Lean proves the geometric consequences of acceptance. The [runner](../external/side-three-covers/Verify.lean) checks the committed witnesses with exact arithmetic.

After regeneration, review the diff, rerun the [side-three checks](../../docs/verification.md#side-three) and build `SquarePacking.CubePacking.Finite`.
