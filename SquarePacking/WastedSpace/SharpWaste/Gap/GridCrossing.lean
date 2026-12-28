module

public import SquarePacking.WastedSpace.SharpWaste.Gap.GridScale
import Mathlib.Tactic.Linarith

/-! # A margin excluding crossings of a fixed line during the entire flight -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans

namespace CoverGrid

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}
    {L γ D H W A : ℝ} {N k : ℕ} {c : ℕ → ℝ}

open scoped Interval

/-- Compare the height gap at the wall or cut with the length of
the actual flight. Returning to the same side cannot hide a crossing. -/
theorem no_crossing (pair : TransversePair F G) (na : 0 ≤ A) (small : A ≤ 1 / 4)
    (slow : ∀ z, |v z| ≤ A) (nh : 0 ≤ H) {q a b z : ℝ}
    (out : edge G A H a b q < |leafX F G a z - q|)
    (t : ℝ) (ht : t ∈ uIcc (leafTime F G a z) (leafTime F G b z)) :
    |F.position t z - leafX F G a z| < |leafX F G a z - q| := by
  let x := leafX F G a z
  let y := leafX F G b z
  let d := |leafTime F G b z - leafTime F G a z|
  have step : |y - x| ≤ A * d := by
    have le := travel F na slow (leafTime F G a z) (leafTime F G b z) z
    rwa [pair.along,pair.along] at le
  have gw (p) : |w p| ≤ 1 / 4 := by
    simpa only [pair.normal,abs_neg] using (slow p.swap).trans small
  have upper : d ≤ height G a b q + 1 / 2 * |x - q| + 1 / 4 * |y - x| := by
    have add (u f c g : ℝ) : |u - g| ≤ |u - f| + |f - c| + |c - g| := by
      linarith only [abs_sub_le u c g,abs_sub_le u f c]
    change |G.position y b - G.position x a| ≤ _
    unfold height
    linarith only [add (G.position y b) (G.position q b) (G.position q a) (G.position x a),
      travel G (by norm_num : (0 : ℝ) ≤ 1 / 4) gw q y b,
      travel G (by norm_num : (0 : ℝ) ≤ 1 / 4) gw x q a,abs_sub_comm q x,abs_sub_le y x q]
  have dist : |t - leafTime F G a z| ≤ d := by
    unfold d
    rcases ht with ⟨h,h'⟩
    rcases le_total (leafTime F G a z) (leafTime F G b z) with le | le
    · rw [min_eq_left le] at h
      rw [max_eq_right le] at h'
      rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr le)]
      linarith
    rw [min_eq_right le] at h
    rw [max_eq_left le] at h'
    rw [abs_of_nonpos (sub_nonpos.mpr h'),abs_of_nonpos (sub_nonpos.mpr le)]
    linarith
  have cost := (travel F na slow (leafTime F G a z) t z).trans
    (mul_le_mul_of_nonneg_left dist na)
  rw [pair.along] at cost
  change 2 * (A * (height G a b q + 4 * H)) < |x - q| at out
  apply cost.trans_lt
  change A * d < |x - q|
  linarith only [out,step,mul_le_mul_of_nonneg_left upper na,mul_nonneg na nh,
    mul_le_mul_of_nonneg_right small (abs_nonneg (x - q)),
    mul_le_mul_of_nonneg_right small (abs_nonneg (y - x)),abs_nonneg (x - q)]

end CoverGrid

end SquarePacking.WastedSpace.SharpWaste.Gap
