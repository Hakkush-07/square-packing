module

public import SquarePacking.WastedSpace.SharpWaste.SectionFlat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A box centered on a path or on a straight line

The starting interval has radius S. Its transported sections need
only contain the target intervals of radius R. Keep the error from
the reference path separate from the cost of bad labels.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

def flatError (C R H B : ℝ) :=
  2 * R * (4 / H * B + 2 * R * (H + 2 * Real.pi * (C * H * B + R * (4 * H ^ 2))))

theorem flat_box :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ slopeCutoffAngle → ∀ d : TransportDirection,
      let tile := P.pinwheelCompletion
      let v := d.sectionVelocity (capVelocity tile δ)
      ∀ {s r : ℝ} (F : TransverseFlow v s) {D}, EntryBudget tile δ d F r D →
      s ≤ -1 → gridPhase s = 1 → ∀ {x a u S R H B : ℝ},
      0 < S → 0 < R → 0 < H → H ≤ δ / 2 → D x ≤ H →
      Icc (x - S) (x + S) ⊆ Icc 0 L → Icc (u - R) (u + R) ⊆ Icc s r →
      (∫ y in Icc (x - S) (x + S), D y) ≤ B →
      (∀ t ∈ Icc (u - R) (u + R), |F.position t x - a| + R + B ≤ S) →
      ∃ b : ℂ, (∫ p in box (a, u) R, ‖phaseSection tile d p.2 p.1 - b‖) ≤
        flatError C R H B := by
  obtain ⟨C, hc, src⟩ := source_budget
  obtain ⟨_, _, flow⟩ := packing_flow
  refine ⟨C, hc, ?_⟩
  intro n L P hl δ hp hs d tile v s r F D budget ext step x a u S R H B ps pr ph hh hx
    inside times charge travel
  have hd := P.pinwheelCompletion_disjoint hl hl
  have hs' : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  have cv : ContDiff ℝ 1 v := (flow tile hd hp hs' d).1
  let Q := sourceIntegral F u (windowSource tile δ d) x
  let b := gridPhase (-Q)
  let f := fun p : Point => ‖phaseSection tile d p.2 p.1 - b‖
  let ε := H + 2 * Real.pi * (C * H * B + R * (4 * H ^ 2))
  let I := Icc (a - R) (a + R)
  let J := Icc (u - R) (u + R)
  have cap (p) : f p ∈ Icc 0 2 :=
    ⟨norm_nonneg _, (norm_sub_le ..).trans_eq (by norm_num [norm_phaseSection, b])⟩
  have mf : Measurable f :=
    ((measurable_axialPhase (sections_disjoint hd d)).sub measurable_const).norm
  have inf : IntegrableOn f (box (a, u) R) := by
    apply (integrableOn_const (C := (2 : ℝ)) (compact_box _ _).measure_lt_top.ne).mono'
      mf.aestronglyMeasurable
    exact ae_of_all _ fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (cap p).1]; exact (cap p).2
  have prod : (volume : Measure Point).restrict (box (a, u) R) =
      (volume.restrict I).prod (volume.restrict J) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]; rfl
  rw [IntegrableOn, prod] at inf
  have nb := (integral_nonneg (μ := volume.restrict _) budget.nonneg).trans charge
  have ne : 0 ≤ ε := by unfold ε; positivity
  refine ⟨b, ?_⟩
  change (∫ p in box (a, u) R, f p) ≤ 2 * R * (4 / H * B + 2 * R * ε)
  rw [prod, integral_prod_symm _ inf]
  have ic : IntegrableOn (fun _ => 4 / H * B + 2 * R * ε) J :=
    integrableOn_const measure_Icc_lt_top.ne
  apply le_trans _ (show (∫ _ in J, 4 / H * B + 2 * R * ε) = _ by
    rw [setIntegral_const, smul_eq_mul, show volume.real J = 2 * R from length_side _ pr.le]).le
  apply setIntegral_mono_on inf.integral_prod_right ic measurableSet_Icc
  intro t ht
  have time := times ht
  have covers := budget.covers cv time ps ((add_le_add le_rfl charge).trans (travel t ht))
  apply (clipped_section F cv budget.integrable budget.nonneg pr.le ph
    (by linarith [Real.pi_le_four] : H ≤ 1) ne (fun y => budget.jac y t time) covers
    (g := fun w => f (w, t)) (mf.comp (measurable_id'.prodMk measurable_const))
    (fun w => cap (w, t)) ?_).trans
  · exact add_le_add (mul_le_mul_of_nonneg_left charge (by positivity)) le_rfl
  intro y hy dy
  have cost := (budget.low y (dy.trans hh) t time).2.2.2
  unfold pathResidual at cost
  rw [show phaseSection tile d s y = 1 from entry_phase P hl d (by linarith) step
    (inside hy)] at cost
  apply (chord_from_source (Q := Q) (cost.trans dy)).trans
  have dt : |t - u| ≤ R := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have du : u ∈ J := ⟨by linarith, by linarith⟩
  have cx : x ∈ Icc (x - S) (x + S) := ⟨by linarith, by linarith⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((src tile hd hp hs d F budget hy cx time (times du) ph hh dy hx).trans
      (add_le_add (mul_le_mul_of_nonneg_left charge (by positivity))
        (mul_le_mul_of_nonneg_right dt (by positivity)))) (by positivity))

end SquarePacking.WastedSpace.SharpWaste
