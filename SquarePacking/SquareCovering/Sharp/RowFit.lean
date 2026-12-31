module

public import SquarePacking.SquareCovering.Sharp.RowCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An affine fit to the transported sum on every subinterval of a row -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L K M e α T δ : ℝ} {z : Point}

def RowFit (t : Fin n → UnitSquare) (L : ℝ) (z : Point) (M e T g D : ℝ) : Prop :=
  ∃ (β : ℝ) (c : ℂ), ‖c‖ = 1 ∧ |β| ≤ Real.pi / 4 ∧ |Real.sin β| ≤ 2 * T * e ∧
    |g - abs β| ≤ D ∧ ∀ I ⊆ rowSpan z.1 (M / e),
      e ^ 2 * (∫ x in I, sectionError (tracePhase t L .vertical z.2) c (Real.sin β) x) ≤ D

def rowTolerance (α : ℝ) := min (Real.pi / 96) (α / 2)

theorem rowTolerance_pos (ha : 0 < α) : 0 < rowTolerance α :=
  lt_min (by positivity) (by positivity)

private theorem allowance (M α W : ℝ) (nw : 0 ≤ W) :
    W ≤ rowFactor M α * W ∧ variationCost M W ≤ rowFactor M α * W ∧
    2 * (variationCost M W + profileCost M α W) ≤ rowFactor M α * W := by
  rw [variation_linear, profile_linear]
  unfold rowFactor
  have av := mul_le_mul_of_nonneg_right (le_abs_self (variationCost M 1)) nw
  have ap := mul_le_mul_of_nonneg_right (le_abs_self (profileCost M α 1)) nw
  have nv := mul_nonneg (abs_nonneg (variationCost M 1)) nw
  have np := mul_nonneg (abs_nonneg (profileCost M α 1)) nw
  constructor
  · linarith
  constructor <;> linarith

/-- One threshold controls the reference angle, the box variation and the
trace transfer. There is no exceptional family of heights to choose. -/
theorem covering_row (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hk : 0 ≤ K) (h : Control t L (fun p => K * density t L 12 p))
    (hm : 10 ≤ M) (he : 0 < e) (he' : e ≤ 1) (ha : 0 < α) (ha' : α ≤ 1 / 4)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (room : (T + α) * e ≤ δ / 2)
    (band : ‖vector t L δ z‖ ∈ Icc (3 * α * e) (T * e))
    (flat : horizontalFlat (complete t L) M e α z)
    (small : rowFitCost t L K M e α z ≤ rowTolerance α * e) :
    RowFit t L z M e T ‖vector t L δ z‖ (rowFitCost t L K M e α z) := by
  let f := modelFrame t L z M e
  let W := boxError t L K z (100 * M / e)
  let D := rowFitCost t L K M e α z
  have nw : 0 ≤ W := boxError_nonneg t L hk z _
  have w := cost_nonneg t L hk z
  have nt : 0 ≤ traceCost t L (M / e) z := integral_nonneg fun _ => norm_nonneg _
  have pm : 0 < M := by linarith
  have na := abs_nonneg (reference t L z - f.angle)
  have left : 3 * boxCost t L K z + |reference t L z - f.angle| ≤ D :=
    le_add_of_nonneg_right (by have := rowFactor_pos M α; unfold W at nw; positivity)
  have right : e * rowFactor M α * W + e ^ 2 * traceCost t L (M / e) z ≤ D :=
    le_add_of_nonneg_left (add_nonneg (by positivity) na)
  have tiny : D ≤ α * e / 2 := small.trans
    ((mul_le_mul_of_nonneg_right (min_le_right ..) he.le).trans_eq (by ring))
  have box : rowFactor M α * W ≤ rowTolerance α := by
    apply le_of_mul_le_mul_right _ he
    rw [mul_comm _ e, ← mul_assoc]
    exact (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) nt)).trans (right.trans small)
  obtain ⟨size, var, both⟩ := allowance M α W nw
  have low := size.trans (box.trans (min_le_left ..))
  have vr := var.trans (box.trans ((min_le_right ..).trans
    (show α / 2 ≤ α * M / 2 by nlinarith)))
  obtain ⟨i, hi, _⟩ := c.label hl z
  let q := complete t L i
  have cmp : |‖vector t L δ z‖ - min q.inclination δ| ≤ 2 * boxCost t L K z := by
    apply (magnitude_error c hl h hp hs (incident_near hi)).trans
    unfold boxCost
    linarith only [mul_nonneg variation_nonneg (h.nonneg z)]
  obtain ⟨lo, up, half, inc⟩ := cap_band ha he hs room q band.1 band.2
    (cmp.trans (by linarith only [left, na, tiny, w]))
  have err : |q.signedAngle - f.angle| ≤ boxCost t L K z + |reference t L z - f.angle| := by
    apply (abs_sub_le _ (reference t L z) _).trans
    rw [abs_sub_comm _ (reference t L z)]
    exact add_le_add (((angle_fields c hl h z).2.2 i hi).2
      (show q.inclination ≤ Real.pi / 8 by linarith [Real.pi_pos])) le_rfl
  have close := err.trans (by linarith only [left, tiny, w] : _ ≤ α * e / 2)
  obtain ⟨freq, sine⟩ := reference_sine_band ha he q lo up inc close
  have angle := (abs_abs_sub_abs_le_abs_sub q.signedAngle f.angle).trans err
  rw [q.abs_signedAngle] at angle
  have top : |f.angle| ≤ Real.pi / 4 := by
    linarith only [(abs_le.mp angle).1, up, left, tiny, w, room, hs, Real.pi_pos]
  rw [min_eq_left (by linarith : q.inclination ≤ δ)] at cmp
  have gap := (abs_sub_le _ q.inclination |f.angle|).trans (add_le_add cmp angle)
  obtain ⟨b, mb⟩ := flat
  obtain ⟨k, nk, row, _⟩ := affine_model c hl opt hk h hm he he' ha ha' hi inc low vr freq b mb
  let j := affinePhase f k (0, z.2)
  have eq (x : ℝ) : sectionPhase j (Real.sin f.angle) x = affinePhase f k (x, z.2) := by
    unfold j sectionPhase
    rw [affinePhase_eq, affinePhase_eq, mul_assoc, ← gridPhase_add]
    simp only [zero_mul, zero_add, add_comm]
  refine ⟨f.angle, j, (norm_affinePhase ..).trans nk, top, sine,
    gap.trans (by linarith only [left]), ?_⟩
  intro I hI
  have pos := div_pos pm he
  have hrow := row z.2 ⟨by linarith, by linarith⟩ I hI
  have tr := full_trace c hl opt f k z hI
  simp_rw [sectionError, eq]
  apply (mul_le_mul_of_nonneg_left tr (sq_nonneg e)).trans
  rw [sq e] at right
  rw [mul_add, sq e, mul_assoc e e]
  exact (add_le_add ((mul_le_mul_of_nonneg_left (hrow.trans both) he.le).trans_eq
    (mul_assoc ..).symm) le_rfl).trans right

end SquarePacking.SquareCovering.Sharp
