module

public import SquarePacking.WastedSpace.SharpWaste.OffsetSeparation
public import SquarePacking.WastedSpace.SharpWaste.UnitProfileScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From horizontal flatness to a detectable horizontal profile

A transverse shift through α turns inside the rotated box gives a
fixed lower bound for one of the two factors in (A4). Only the lower
frequency bound is used. No flatness error is added to (A4).
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {ι : Type*} {tile : ι → UnitSquare} {R M e α : ℝ}

private theorem offset_cost {F : Point → ℂ} (mf : Measurable F) (nf : ∀ u, ‖F u‖ = 1)
    (frame : UnitSquare) (hr : 0 < R)
    (ha : 0 < α) (ha' : α ≤ 1 / 4) (freq : α ≤ R / 2 * |Real.sin frame.angle|)
    (b : ℂ) {c : ℂ} (hc : ‖c‖ = 1) :
    2 * α * R ^ 2 ≤ (∫ u in box 0 R, ‖F u - c‖) +
      ∫ u in box 0 R, ‖gridPhase (horizontalOffset frame u) * F u - b‖ := by
  let d := fun u => gridPhase (horizontalOffset frame u)
  have md : Measurable d :=
    continuous_gridPhase.measurable.comp (by unfold horizontalOffset; fun_prop)
  have int {f : Point → ℂ} (m : Measurable f) (n : ∀ p, ‖f p‖ = 1) (z : ℂ) :
      IntegrableOn (fun u => ‖f u - z‖) (box 0 R) := by
    apply (integrableOn_const (C := 1 + ‖z‖) (compact_box _ _).measure_ne_top).mono'
      (m.sub measurable_const).norm.aestronglyMeasurable
    exact ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le ..).trans_eq (by rw [n])
  have fi := int mf nf c
  have gi := int (f := fun u => d u * F u) (md.mul mf)
    (fun u => by
      rw [norm_mul, show ‖F u‖ = 1 from nf u, mul_one]
      exact norm_gridPhase _) b
  apply (offset_separation frame hr ha ha' freq b hc).trans
  rw [← integral_add fi gi]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (fi.add gi)
  apply ae_of_all
  intro u
  apply (norm_sub_le_norm_sub_add_norm_sub _ (d u * F u) _).trans
  change ‖d u * c - d u * F u‖ + _ ≤ ‖F u - c‖ + _
  rw [← mul_sub, norm_mul, show ‖d u‖ = 1 from norm_gridPhase _, one_mul, norm_sub_rev c]

/-- In section coordinates this test applies to both physical directions. -/
theorem exists_offset_test {F : Point → ℂ} (mf : Measurable F) (nf : ∀ u, ‖F u‖ = 1)
    (frame : UnitSquare) (hm : 10 ≤ M) (he : 0 < e)
    (ha : 0 < α) (ha' : α ≤ 1 / 4) (freq : α * e ≤ |Real.sin frame.angle|)
    (b : ℂ) (flat : e ^ 2 * (∫ u in box 0 (3 * M / e),
      ‖gridPhase (horizontalOffset frame u) * F u - b‖) ≤ α * M ^ 2)
    {B : ℝ → ℝ} (var : VariationBound F (3 * M / e) B)
    (small : e * (∫ x in spanI (3 * M / e), B x) ≤ α * M / 2) :
    ∃ a, DiagonalTest (3 * M) 1 a ∧
      α * M / 4 ≤ ‖profileTest a (scaledPhase F e) (3 * M)‖ := by
  have hp : 0 < M := by linarith
  obtain ⟨a, c, test, hc, _, area⟩ := var.scaled_unit_test hp he mf nf
  have r : 0 < 3 * M / e := by positivity
  have band : α ≤ 3 * M / e / 2 * |Real.sin frame.angle| := by
    apply le_trans _ (mul_le_mul_of_nonneg_left freq (by positivity : 0 ≤ 3 * M / e / 2))
    rw [show 3 * M / e / 2 * (α * e) = 3 * M / 2 * α by field_simp]
    exact le_mul_of_one_le_left ha.le (by linarith)
  have sep := mul_le_mul_of_nonneg_left (offset_cost mf nf frame r ha ha' band b hc)
    (sq_nonneg e)
  rw [show e ^ 2 * (2 * α * (3 * M / e) ^ 2) = 18 * α * M ^ 2 by field_simp; ring,
    mul_add] at sep
  refine ⟨a, test, le_of_mul_le_mul_left ?_ hp⟩
  linarith only [sep, area, flat, mul_le_mul_of_nonneg_left small hp.le,
    show 0 ≤ α * M ^ 2 by positivity]

/-- A fixed tolerance in the original coordinates suffices even when the
waste tends to zero. The angular condition uses an absolute value. -/
theorem exists_horizontal_test
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (frame : UnitSquare) (hm : 10 ≤ M) (he : 0 < e)
    (ha : 0 < α) (ha' : α ≤ 1 / 4) (freq : α * e ≤ |Real.sin frame.angle|)
    (b : ℂ) (flat : e ^ 2 * (∫ p in box frame.center (10 * M / e),
      ‖horizontalCharacter tile p - b‖) ≤ α * M ^ 2)
    {B : ℝ → ℝ} (var : VariationBound (rotatedPhase tile frame .horizontal) (3 * M / e) B)
    (small : e * (∫ x in spanI (3 * M / e), B x) ≤ α * M / 2) :
    ∃ a, DiagonalTest (3 * M) 1 a ∧
      α * M / 4 ≤
        ‖profileTest a (scaledPhase (rotatedPhase tile frame .horizontal) e) (3 * M)‖ := by
  have sub : 2 * (3 * M / e) ≤ 10 * M / e := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) he.le
  exact exists_offset_test (measurable_rotatedPhase hd frame .horizontal)
    (norm_rotatedPhase tile frame .horizontal) frame hm he ha ha' freq b
    ((mul_le_mul_of_nonneg_left (horizontal_offset_integral hd frame b sub)
      (sq_nonneg e)).trans flat) var small

end SquarePacking.WastedSpace.SharpWaste
