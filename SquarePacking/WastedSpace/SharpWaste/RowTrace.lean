module

public import SquarePacking.WastedSpace.SharpWaste.PairTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The center and trace errors in angle units

A single nonnegative integrable charge can pay for both errors.
The intercept is specific to this row, while the slope is the sine
of the signed reference angle.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {ι : Type*}

def rowCharacter (tile : ι → UnitSquare) (h x : ℝ) := verticalCharacter tile (x, h)

theorem measurable_rowCharacter {tile : ι → UnitSquare}
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) (h : ℝ) :
    Measurable (rowCharacter tile h) :=
  (measurable_verticalCharacter hd).comp (measurable_id'.prodMk measurable_const)

theorem norm_rowCharacter (tile : ι → UnitSquare) (h x : ℝ) :
    ‖rowCharacter tile h x‖ = 1 := norm_axialPhase ..

def rowSpan (x r : ℝ) := Icc (x - r) (x + r)

/-- Center angle and affine approximation of the vertical phase on the center row. -/
def RowTrace (tile : ι → UnitSquare) (z : Point) (M e T g D : ℝ) : Prop :=
  ∃ (β : ℝ) (c : ℂ), ‖c‖ = 1 ∧ |β| ≤ Real.pi / 4 ∧ |Real.sin β| ≤ 2 * T * e ∧
    |g - abs β| ≤ D ∧ ∀ I ⊆ rowSpan z.1 (M / e),
      e ^ 2 * (∫ x in I, sectionError (rowCharacter tile z.2) c (Real.sin β) x) ≤ D

theorem trace_of_affine {tile : ι → UnitSquare} {z : Point} {M e T g D : ℝ}
    (frame : UnitSquare) (ha : |frame.angle| ≤ Real.pi / 4)
    (hs : |Real.sin frame.angle| ≤ 2 * T * e) (hg : |g - abs frame.angle| ≤ D)
    {c : ℂ} (hc : ‖c‖ = 1)
    (bound : ∀ I ⊆ rowSpan z.1 (M / e), e ^ 2 * (∫ x in I, affineError tile frame c (x, z.2)) ≤ D) :
    RowTrace tile z M e T g D := by
  let b := affinePhase frame c (0, z.2)
  have eq (x : ℝ) : sectionPhase b (Real.sin frame.angle) x = affinePhase frame c (x, z.2) := by
    unfold b sectionPhase
    rw [affinePhase_eq, affinePhase_eq, mul_assoc, ← gridPhase_add]
    simp only [zero_mul, zero_add, add_comm]
  refine ⟨frame.angle, b, (norm_affinePhase ..).trans hc, ha, hs, hg, ?_⟩
  intro I hi
  simp_rw [sectionError, eq]
  exact bound I hi

theorem angle_from_sine {x y : ℝ} (hx : |x| ≤ Real.pi / 4) (hy : |y| ≤ Real.pi / 4) :
    |x - y| ≤ 2 * |Real.sin x - Real.sin y| := by
  have aux (a b : ℝ) (ha : |a| ≤ Real.pi / 4) (hb : |b| ≤ Real.pi / 4) (h : a < b) :
      |b - a| ≤ 2 * |Real.sin b - Real.sin a| := by
    obtain ⟨c, hc, eq⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos h
      Real.continuous_sin.continuousOn (fun x _ => Real.hasDerivAt_sin x)
    have low : 1 / 2 ≤ Real.cos c := by
      rw [← Real.cos_pi_div_three, ← Real.cos_abs c]
      apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
      exact abs_le.mpr ⟨by linarith [hc.1, (abs_le.mp ha).1, Real.pi_pos],
        by linarith [hc.2, (abs_le.mp hb).2, Real.pi_pos]⟩
    rw [abs_of_pos (sub_pos.mpr h)]
    linarith [(le_div_iff₀ (sub_pos.mpr h)).mp (low.trans_eq eq),
      le_abs_self (Real.sin b - Real.sin a)]
  rcases lt_trichotomy y x with h | h | h
  · exact aux y x hy hx h
  · simp [h]
  rw [abs_sub_comm, abs_sub_comm (Real.sin x)]
  exact aux x y hx hy h

end SquarePacking.WastedSpace.SharpWaste
