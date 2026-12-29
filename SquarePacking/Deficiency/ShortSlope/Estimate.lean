module

public import SquarePacking.Deficiency.ShortSlope.Integrand
public import SquarePacking.Deficiency.ShortSlope.Rise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Short-window height estimate for any admissible phase trace

The signed rise uses the same nominal weights as the contact argument.
The trace is sampled on the actual upper tiles. -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.Deficiency.ShortSlope

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows

variable {ι : Type} {tile : ι → UnitSquare} {d : TransportDirection}
    {a D t B ρ h p u : ℝ} {i j : ℤ} {f g : ℤ → ι}
    {w : ℝ → ℝ} {M L N R : ℝ} {Z : ℝ → ℂ}

/-- If D and M have order U, L has order 1/U and N has order 1/U²,
the error has order B² + B/U for bounded mass ratio R. -/
def heightError (D L N R B : ℝ) :=
  D * (L * ((384 * R + 64) * B ^ 2) + N * B) + 40 * L * B

theorem row_estimate (P : PairRows tile d a D t B ρ h p i j f g)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (tiny : 2 * B ≤ 1 / 64) (hu : |u - a| ≤ 1) (W : Kernel w D M L N)
    (wide : 1 ≤ D) (ratio : D ≤ R * M) (T : Trace Z) (trace : OnRow tile d g i j u Z) :
    |M * slope w M Z - rise w a h (level tile d ∘ g) i j| ≤ heightError D L N R B := by
  let c := average w M Z
  let x := fun k : ℤ => h + k - a
  let V := fun k => (w (x k) - w (x k + 1)) * (level tile d (g k) - (t + 1 / 2))
  have hc : ‖c‖ ≤ 1 := T.norm_mean W.toPadded
  have near := phase_mean P hd tiny hu W.toPadded wide ratio T trace
  have supp (z) (hz : z ∉ Icc 10 (D - 10)) : density w c t Z z = 0 := by
    rw [density, W.zero_deriv _ hz, neg_zero, zero_mul]
  have small (k) (hk : k ∈ Finset.Icc i j) : |V k| ≤ 2 * L := by
    unfold V
    rw [abs_mul, mul_comm]
    exact mul_le_mul ((displacement P hk).trans (by linarith))
      (W.slow _ _ (by rw [sub_add_cancel_left]; norm_num)) (abs_nonneg _) (by norm_num)
  have err (k) (hk : k ∈ Finset.Icc i j) (z) (hz : z ∈ coreChord tile d (g k) u) :=
    density_error W hc near (by linarith [P.nonneg] : B ≤ 1 / 64)
      (sample_near P hu hk hz) (displacement P hk) (trace k hk z hz)
  have pl := W.nonneg
  have nb := P.nonneg
  have nn := W.nn
  have nr : 0 ≤ R := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ R * M) W.pos
  have bound := quadrature P hd tiny hu (density_int W T hc t) supp
    (by positivity : 0 ≤ 2 * L) (by positivity : 0 ≤ 8 * L)
    (by positivity : 0 ≤ L * ((384 * R + 64) * B ^ 2) + N * B)
    (density_le W T hc t) small err
  rw [center W (by linarith) T (gridPhase t),
    rise_by_parts P.band W.toPadded _ (t + 1 / 2)]
  exact bound.trans_eq (by unfold heightError; ring)

end SquarePacking.Deficiency.ShortSlope
