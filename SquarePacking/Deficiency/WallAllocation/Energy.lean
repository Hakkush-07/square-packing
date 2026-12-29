module

public import SquarePacking.Deficiency.WallAllocation.Sample
public import SquarePacking.Deficiency.LocalEstimates.Capture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The primitive missed by a finite strip sample

Only strips meeting the path from the chosen wall to the section
are retained. Charge all missing energy before any mesh is chosen. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallAllocation

open WastedSpace.SharpWaste

open LocalEstimates

def captured (g : Point → ℝ) (R : ℝ) (F : Finset ℤ) (x : ℝ) :=
  (∑ i ∈ F, ∫ t in cell R i, g (x, t) ^ 2) / 2

variable {g : Point → ℝ} {R L a b ε : ℝ} {F G : Finset ℤ}

theorem captured_eq (cg : Continuous g) (pr : 0 < R) (F : Finset ℤ) (x : ℝ) :
    (∫⁻ t in cells R F, ENNReal.ofReal (g (x, t) ^ 2)) =
      ENNReal.ofReal (2 * captured g R F x) := by
  have c : Continuous fun t => g (x, t) ^ 2 :=
    (cg.comp (continuous_const.prodMk continuous_id)).pow 2
  rw [cells, lintegral_biUnion_finset (cells_apart pr F) (fun _ _ => measurableSet_Ico),
    captured, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg (fun t => sq_nonneg _))]
  exact Finset.sum_congr rfl fun i _ =>
    (ofReal_integral_eq_lintegral_ofReal (c.integrableOn_Icc.mono_set Ico_subset_Icc_self)
      (ae_of_all _ (fun _ => sq_nonneg _))).symm

theorem primitive_le (cg : Continuous g) (pr : 0 < R) (pe : 0 < ε) (x : ℝ)
    (ab : a ≤ b) (sub : Icc a b ⊆ Icc (-5) (L + 5))
    (keep : ∀ i ∈ F, (cell R i ∩ Icc a b).Nonempty → i ∈ G)
    (loss : (∫⁻ t in Icc (-5) (L + 5) \ cells R F, ENNReal.ofReal (g (x, t) ^ 2)) ≤
      ENNReal.ofReal (2 * ε)) :
    primitive g x a b ≤ captured g R G x + ε := by
  have inc : Icc a b ⊆ cells R G ∪ (Icc (-5) (L + 5) \ cells R F) := by
    intro t ht
    by_cases mem : t ∈ cells R F
    · obtain ⟨i, hi, inside⟩ := mem_iUnion₂.mp mem
      exact Or.inl (mem_iUnion₂.mpr ⟨i, keep i hi ⟨t, inside, ht⟩, inside⟩)
    exact Or.inr ⟨sub ht, mem⟩
  have c : Continuous fun t => g (x, t) ^ 2 :=
    (cg.comp (continuous_const.prodMk continuous_id)).pow 2
  have upper : (∫⁻ t in Icc a b, ENNReal.ofReal (g (x, t) ^ 2)) ≤
      ENNReal.ofReal (2 * captured g R G x) + ENNReal.ofReal (2 * ε) :=
    (lintegral_mono_set inc).trans ((lintegral_union_le _ _ _).trans
      (add_le_add (captured_eq cg pr G x).le loss))
  have nc : 0 ≤ captured g R G x := div_nonneg (Finset.sum_nonneg
    fun _ _ => integral_nonneg (fun _ => sq_nonneg _)) (by norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal c.integrableOn_Icc (ae_of_all _ (fun _ => sq_nonneg _)),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff
      (by positivity), integral_Icc_eq_integral_Ioc] at upper
  rw [primitive, intervalIntegral.integral_of_le ab, integral_div]
  linarith only [upper]

/-- Markov's inequality on the columns outside U. The integral on
the right is precisely the one controlled by axis_energy. -/
theorem missing_width (cg : Continuous g) (pr : 0 < R) (pe : 0 < ε)
    (ab : a ≤ b) (sub : Icc a b ⊆ Icc (-5) (L + 5))
    (keep : ∀ i ∈ F, (cell R i ∩ Icc a b).Nonempty → i ∈ G)
    {U : Set ℝ} (mu : MeasurableSet U) :
    ∃ Z : Set ℝ, MeasurableSet Z ∧
      ENNReal.ofReal (2 * ε) * volume Z ≤
        (∫⁻ p in (Icc 0 L \ U) ×ˢ (Icc (-5) (L + 5) \ cells R F), ENNReal.ofReal (g p ^ 2)) ∧
      ∀ x ∈ Icc 0 L, x ∉ U ∪ Z → primitive g x a b ≤ captured g R G x + ε := by
  let bad := fun x => ∫⁻ t in Icc (-5) (L + 5) \ cells R F, ENNReal.ofReal (g (x, t) ^ 2)
  have m : Measurable (fun p => ENNReal.ofReal (g p ^ 2)) := (cg.pow 2).measurable.ennreal_ofReal
  have mb : Measurable bad := m.lintegral_prod_right'
  let S := {x | ENNReal.ofReal (2 * ε) ≤ bad x}
  have ms : MeasurableSet S := measurableSet_le measurable_const mb
  refine ⟨S ∩ (Icc 0 L \ U), ms.inter (measurableSet_Icc.diff mu), ?_, ?_⟩
  · rw [Measure.volume_eq_prod, setLIntegral_prod _ m.aemeasurable]
    have cost := mul_meas_ge_le_lintegral (μ := volume.restrict (Icc 0 L \ U)) mb
      (ENNReal.ofReal (2 * ε))
    rw [Measure.restrict_apply ms] at cost
    exact cost
  · intro x hx out
    apply primitive_le cg pr pe x ab sub keep
    exact (not_le.mp (show ¬ ENNReal.ofReal (2 * ε) ≤ bad x from fun h =>
      out (.inr ⟨h, hx, fun h' => out (.inl h')⟩))).le

end SquarePacking.Deficiency.WallAllocation
