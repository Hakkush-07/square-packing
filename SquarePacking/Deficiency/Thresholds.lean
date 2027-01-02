module

public import SquarePacking.Deficiency.Thresholds.Deletions
public import SquarePacking.Deficiency.Thresholds.Example
public import SquarePacking.Deficiency.Thresholds.Explicit
public import SquarePacking.Deficiency.Thresholds.Finite
public import SquarePacking.Deficiency.Thresholds.GapMean
public import SquarePacking.Deficiency.Thresholds.Jumps
public import SquarePacking.Deficiency.Thresholds.Numerical
public import SquarePacking.Deficiency.Thresholds.Three

/-! # Fixed deletion thresholds

`deletionThreshold d` is the first side from which d deletions always leave
the minimum side unchanged. The results in `Deficiency.Thresholds` include

* `eight_le_thirteen` and `nine_le_seventeen` for certified finite bounds,
* `inverse` and `last_failure` for the exact relation with `cStar`,
* `superadditive` and `block_bound` for combining finite examples,
* `deletionThreshold_theta` for the order d^(8/3),
* `tendsto_iff` and `tendsto_deficiency_iff` for the two coefficient problems,
* `normalized_liminf`, `normalized_limsup` and `limit_points` for the whole interval,
* `gap_limsup` and `dyadic_jumps` for the additive and relative changes,
* `gapRatio_cesaro` for the mean normalized gap given a threshold limit,
* `quadratic_lower`, `three_lower` and `hosono_lower` for explicit lower bounds,
* `effective_upper` and `large_upper` for explicit upper bounds,
* `hosono_liminf`, `separated_upper` and `middle_upper` for numerical coefficients,
* `Example.jumps` for an abstract comparison sequence unrelated to actual packings.

The order, limit identities and gap laws use no external inputs. Import
`SquarePacking.Deficiency.SharpLimit` for the sharp one-sided estimates
and the limits using Hosono's upper bound.
-/
