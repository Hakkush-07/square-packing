module

public import SquarePacking.WastedSpace.FourAngles.FirstExtra

/-! # A four-orientation upper bound for square packing

The construction uses the slopes 0, −t, s and s − t from a single frame.
For t = 1/m, `reciprocal_frame` supplies the parameters and `schedule`
chooses the height of an ordinary layer by rounding.

* `Layer.Scheduled.fits` packs m times the row count between the cuts.
* `ordinary` adds the upright strip and bounds the loss on moving the origin.
* `ordinary_pair` joins a right and a left layer with the same angle list.
* `firstReset_error` and `overshoot` locate the first crossing of η = p^(1/4).
* `Run.height_error` bounds the accumulated rounding error by four.
* `ordinary_run` bounds the loss up to the switch by (2 + 6η)p times the rise.
* `reset_run` uses ramps and tents to return to the starting cut and width interval.
* `wall` handles the full range of heights and both endpoints of the width interval.
* `board` applies `rounded_square` with four copies of the wall estimate.
* `explicit_upper` gives the coefficient and an explicit remainder.
  `uniform_upper` is uniform for fractional parts bounded away from one.
* `envelope` caps the band size and keeps the shortfall in the error,
  giving a uniform estimate on the whole interval, including both endpoints.
* `trial_count` uses the area bound to choose the slope before enlarging the
  board. `inverse` gives the resulting side estimate for large tile counts.
* `first_extra_limsup` specializes the bound to one extra square.

The public bounds in `SquarePacking.WastedSpace` are `four_orientation_upper`
for fixed fractional parts and `four_orientation_side` for every positive count.
-/
