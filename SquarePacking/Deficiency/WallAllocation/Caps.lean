module

public import SquarePacking.Deficiency.WallAllocation.Bands
public import SquarePacking.WastedSpace.SharpWaste.Spans.Peak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Caps on the two sides of a common cut

Use both endpoint values in the same formula. The exterior endpoint
is zero, so only the common cut contributes to the integral. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallAllocation

open WastedSpace.SharpWaste

open Spans Charging

variable {ι : Type} {tile : ι → UnitSquare} {δ ν μ y x t d : ℝ}
    {Q : Tube tile δ} {R : Work}

private theorem two_sides (f : ℝ → ℝ) (hx : x ∈ Icc y t) :
    ENNReal.ofReal (2 * f x) ≤
      eVariationOn f (Icc y t) + ENNReal.ofReal (f y) + ENNReal.ofReal (f t) := by
  have side {z : ℝ} (I : Set ℝ) (hz : z ∈ I) (inX : x ∈ I) :
      ENNReal.ofReal (f x) ≤ eVariationOn f I + ENNReal.ofReal (f z) := by
    have diff := eVariationOn.edist_le f inX hz
    rw [edist_dist, Real.dist_eq] at diff
    calc
      _ ≤ ENNReal.ofReal (|f x - f z| + f z) :=
        ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (le_abs_self _))
      _ ≤ _ := (ENNReal.ofReal_add_le ..).trans (add_le_add diff le_rfl)
  have left := side (Icc y x) (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1)
  have right := side (Icc x t) (right_mem_Icc.mpr hx.2) (left_mem_Icc.mpr hx.2)
  have eq := eVariationOn.Icc_add_Icc f hx.1 hx.2 (mem_univ _)
  simp only [univ_inter] at eq
  rw [two_mul, ← eq]
  exact (ENNReal.ofReal_add_le ..).trans ((add_le_add left right).trans_eq (by ac_rfl))

def cap (Q : Tube tile δ) (R : Work) (ν μ d y t : ℝ) :=
  (((middleVariation Q R ν μ y t).toReal + middleProfile Q R ν μ y +
    middleProfile Q R ν μ t) / 2 + Q.floor / Q.M) / d

theorem middle_nonneg (Q : Tube tile δ) (R : Work) (ν μ x : ℝ) :
    0 ≤ middleProfile Q R ν μ x := le_max_right _ _

theorem cap_nonneg (basic : Q.Basic) (pd : 0 < d) : 0 ≤ cap Q R ν μ d y t := by
  have left := middle_nonneg Q R ν μ y
  have right := middle_nonneg Q R ν μ t
  have floor := basic.floor
  have pm := basic.weight.pos
  unfold cap
  positivity

/-- A bounded cap forces the upper truncation to be inactive. -/
theorem bounded (basic : Q.Basic) (pd : 0 < d)
    (fin : middleVariation Q R ν μ y t ≠ ∞)
    (small : ν + d * cap Q R ν μ d y t < μ) (hx : x ∈ Icc y t) :
    uncut Q R x ≤ ν + d * cap Q R ν μ d y t := by
  have nn := div_nonneg basic.floor basic.weight.pos.le
  have left := middle_nonneg Q R ν μ y
  have right := middle_nonneg Q R ν μ t
  have price := two_sides (middleProfile Q R ν μ) hx
  change _ ≤ middleVariation Q R ν μ y t + _ + _ at price
  rw [← ENNReal.ofReal_toReal fin, ← ENNReal.ofReal_add ENNReal.toReal_nonneg left,
    ← ENNReal.ofReal_add (by positivity) right,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at price
  unfold cap at small ⊢
  rw [mul_div_cancel₀ _ pd.ne'] at small ⊢
  have below := le_max_left (min (Q.clipped R x) μ - ν) (0:ℝ)
  change _ ≤ middleProfile Q R ν μ x at below
  have le : min (Q.clipped R x) μ ≤ ν + ((middleVariation Q R ν μ y t).toReal +
      middleProfile Q R ν μ y + middleProfile Q R ν μ t) / 2 := by linarith only [below, price]
  have unclipped := (min_le_iff.mp le).resolve_right (by linarith only [nn, small])
  have floor : uncut Q R x - Q.floor / Q.M ≤ Q.clipped R x := le_max_left ..
  linarith only [floor, unclipped]

theorem exterior {n : ℕ} {L : ℝ} {P : Packing (Fin n) L L}
    {Q : Tube P.pinwheelCompletion δ} (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (basic : Q.Basic) (zero : Q.slope = 0) (nv : 0 ≤ ν) (out : x ≤ -2 ∨ L + 2 ≤ x) :
    middleProfile Q R ν μ x = 0 := by
  rw [middleProfile, Tube.clipped, Tube.patched_zero hl hp hs out, zero, sub_zero, abs_zero,
    cut, cut, max_eq_right (sub_nonpos.mpr (div_nonneg basic.floor basic.weight.pos.le)),
    max_eq_right (sub_nonpos.mpr ((min_le_left _ _).trans nv))]

end SquarePacking.Deficiency.WallAllocation
