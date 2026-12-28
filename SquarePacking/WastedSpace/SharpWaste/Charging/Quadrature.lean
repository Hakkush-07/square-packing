module

public import SquarePacking.WastedSpace.SharpWaste.Charging.SampleIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Quadrature on an almost complete row

Compare both signs against a constant majorant on the whole span.
Only the two outer positions and the sum of the chord deficits enter.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {α : Type*} {S : Finset α} {f : ℝ → ℝ} {v e h : α → ℝ}
    {J : α → Set ℝ} {a b D E : ℝ}

structure Cores (S : Finset α) (J : α → Set ℝ) (h : α → ℝ) (a b E : ℝ) : Prop where
  span : b - a ≤ S.card + E
  order : a ≤ b
  apart : (S : Set α).PairwiseDisjoint J
  meas : ∀ i ∈ S, MeasurableSet (J i)
  sub : ∀ i ∈ S, J i ⊆ Icc a b
  deficit : ∀ i ∈ S, 0 ≤ h i ∧ h i ≤ 1 ∧ volume.real (J i) = 1 - h i

namespace Cores

private theorem upper (C : Cores S J h a b E)
    (fi : Integrable f) (supp : ∀ x ∉ Icc a b, f x = 0)
    (nn : 0 ≤ D) (bd : ∀ x, f x ≤ D) (small : ∀ i ∈ S, -D ≤ v i)
    (ne : ∀ i ∈ S, 0 ≤ e i)
    (core : ∀ i ∈ S, ∀ x ∈ J i, f x - v i ≤ e i) :
    (∫ x, f x) - ∑ i ∈ S, v i ≤ (∑ i ∈ S, e i) + D * (E + 2 * ∑ i ∈ S, h i) := by
  have k : IntegrableOn (fun _ : ℝ => D) (Icc a b) := integrableOn_const measure_Icc_lt_top.ne
  let g := fun x => D - f x
  have ig : IntegrableOn g (Icc a b) := k.sub fi.integrableOn
  have total : (∑ i ∈ S, (D - v i - e i - 2 * D * h i)) ≤ ∫ x in Icc a b, g x := by
    apply le_trans (b := ∑ i ∈ S, ∫ x in J i, g x)
    · apply Finset.sum_le_sum
      intro i hi
      have val := setIntegral_mono_on (μ := volume)
        (integrableOn_const (C := D - v i - e i) (measure_ne_top_of_subset (C.sub i hi)
          measure_Icc_lt_top.ne)) (ig.mono_set (C.sub i hi)) (C.meas i hi)
        (fun x hx => by dsimp [g]; linarith only [core i hi x hx])
      obtain ⟨n, _, eq⟩ := C.deficit i hi
      rw [setIntegral_const, smul_eq_mul, eq] at val
      linarith only [val, mul_nonneg (show 0 ≤ D + v i + e i by linarith [ne i hi, small i hi]) n]
    rw [← integral_biUnion_finset S C.meas C.apart (fun i hi => ig.mono_set (C.sub i hi))]
    exact setIntegral_mono_set ig (ae_of_all _ fun x => sub_nonneg.mpr (bd x))
      (Filter.Eventually.of_forall (iUnion₂_subset C.sub))
  unfold g at total
  rw [integral_sub k fi.integrableOn, setIntegral_const, smul_eq_mul, Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr C.order), setIntegral_eq_integral_of_forall_compl_eq_zero supp,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum] at total
  linarith only [total, mul_le_mul_of_nonneg_right C.span nn]

theorem compare (C : Cores S J h a b E)
    (fi : Integrable f) (supp : ∀ x ∉ Icc a b, f x = 0)
    (nn : 0 ≤ D) (bd : ∀ x, |f x| ≤ D) (small : ∀ i ∈ S, |v i| ≤ D)
    (ne : ∀ i ∈ S, 0 ≤ e i)
    (core : ∀ i ∈ S, ∀ x ∈ J i, |f x - v i| ≤ e i) :
    |(∫ x, f x) - ∑ i ∈ S, v i| ≤ (∑ i ∈ S, e i) + D * (E + 2 * ∑ i ∈ S, h i) := by
  refine abs_le'.mpr ⟨C.upper fi supp nn (fun x => (abs_le.mp (bd x)).2)
    (fun i hi => (abs_le.mp (small i hi)).1) ne
    (fun i hi x hx => (abs_le.mp (core i hi x hx)).2), ?_⟩
  have l := C.upper (v := fun i => -v i) (f := fun x => -f x) fi.neg
    (fun x hx => by rw [supp x hx, neg_zero]) nn (fun x => (abs_le'.mp (bd x)).2)
    (fun i hi => neg_le_neg (abs_le.mp (small i hi)).2) ne
    (fun i hi x hx => by linarith only [(abs_le.mp (core i hi x hx)).1])
  rw [integral_neg, Finset.sum_neg_distrib] at l
  linarith only [l]

end Cores

end SquarePacking.WastedSpace.SharpWaste.Charging
