module

public import SquarePacking.WastedSpace.SharpWaste.Charging.SampleIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Lifting the upper row in a material window

The same complex fit as in the transport theorem yields real
errors at the bottoms of the upper squares. The fitted
intercept is free to depend on the section.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

theorem upper_lift {ι α : Type*} {tile : ι → UnitSquare}
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    {d : TransportDirection} {S : Finset α} {I : α → ι} {a b t s : ℝ}
    (once : Set.InjOn I S) (row : SampleRow (d.sectionTile ∘ tile ∘ I) S a b t)
    (small : (b - a) * |s| ≤ 1 / 8) {c : ℂ} (hc : ‖c‖ = 1) :
    let q := d.sectionTile ∘ tile ∘ I
    ∃ z : ℝ, (∑ i ∈ S, |Interface.residual z s (q i)|) ≤
      (∫ x in Icc a b, sectionError (phaseSection tile d t) c s x) +
      ∑ i ∈ S, (Real.pi * (|(q i).angle| + |s| / 4) + 2 * |(q i).angle|) := by
  intro q
  have span (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      |ordinate s (q i) - ordinate s (q j)| ≤ 1 / 4 := by
    have xi : (q i).center.1 ∈ Icc (a + 1 / 4) (b - 1 / 4) := row.room i hi
    have xj : (q j).center.1 ∈ Icc (a + 1 / 4) (b - 1 / 4) := row.room j hj
    have xx : |((q i).center.1 - (q j).center.1) * s| ≤ 1 / 8 := by
      rw [abs_mul]
      apply le_trans _ small
      exact mul_le_mul_of_nonneg_right (abs_le.mpr
        ⟨by linarith [xi.1, xj.2], by linarith [xj.1, xi.2]⟩) (abs_nonneg _)
    have yi : |(q i).center.2 - t| ≤ 1 / 16 := row.close i hi
    have yj : |(q j).center.2 - t| ≤ 1 / 16 := row.close j hj
    unfold ordinate
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp yi, abs_le.mp yj, abs_le.mp xx])
  obtain ⟨z, bound⟩ := common_lift S (fun i => ordinate s (q i)) c span
  have cost := bound.trans (sample_integral hd once row hc s)
  have center (i) (hi : i ∈ S) :
      |Interface.residual z s (q i)| ≤ |ordinate s (q i) - z| + 2 * |(q i).angle| := by
    have h := face_error (η := 1 / 10) le_rfl (q := q i)
      (by linarith [show |(q i).angle| ≤ 1 / 640 from row.angle i hi])
      (by norm_num : |-(1 / 2 : ℝ)| ≤ 1 / 2)
      (by simp : |(q i).center.1 - (q i).center.1| ≤ 1 / 2)
    unfold Interface.residual ordinate
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp h, abs_le.mp (le_refl
      |(q i).center.2 - 1 / 2 - (q i).center.1 * s - z|)]
  refine ⟨z, (Finset.sum_le_sum center).trans ?_⟩
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at cost ⊢
  linarith only [cost]

end SquarePacking.WastedSpace.SharpWaste.Charging
