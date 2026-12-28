module

public import SquarePacking.WastedSpace.SharpWaste.FlatBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Selecting an entering label and its neighborhood at once

Use a fixed neighborhood for a prescribed test scale. Its integrated
cost is exactly its length times the total label charge.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

def neighborhoodCost (D : ℝ → ℝ) (S x : ℝ) := ∫ y in Icc (x - S) (x + S), D y

theorem neighborhood_cost {D : ℝ → ℝ} (md : Measurable D) (ii : Integrable D)
    {S : ℝ} (hs : 0 < S) :
    Measurable (neighborhoodCost D S) ∧ Integrable (neighborhoodCost D S) ∧
      (∫ x, neighborhoodCost D S x) = 2 * S * ∫ y, D y := by
  let μ := (volume : Measure ℝ).restrict (Icc (-S) S)
  let f := fun p : ℝ × ℝ => D (p.1 + p.2)
  have mf : Measurable f := md.comp (measurable_fst.add measurable_snd)
  have eq : neighborhoodCost D S = fun x => ∫ u, f (x, u) ∂μ := by
    ext x
    have e : (fun u => x + u) ⁻¹' Icc (x - S) (x + S) = Icc (-S) S := by
      ext y
      simp [sub_eq_add_neg]
    have h := (measurePreserving_add_left volume x).setIntegral_preimage_emb
      (Homeomorph.addLeft x).measurableEmbedding D (Icc (x - S) (x + S))
    rw [e] at h
    exact h.symm
  have int : Integrable f (volume.prod μ) := by
    apply (integrable_prod_iff' mf.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun t =>
      ((measurePreserving_add_right volume t).integrable_comp ii.aestronglyMeasurable).mpr ii, ?_⟩
    have e (t) : (∫ x, ‖f (x, t)‖) = ∫ x, ‖D x‖ :=
      integral_add_right_eq_self (fun x => ‖D x‖) t
    simp_rw [e]
    exact integrable_const _
  rw [eq]
  refine ⟨mf.stronglyMeasurable.integral_prod_right'.measurable, int.integral_prod_left, ?_⟩
  rw [← integral_prod f int, integral_prod_symm f int]
  have length : μ.real univ = 2 * S := by
    rw [measureReal_restrict_apply_univ, Real.volume_real_Icc, max_eq_left (by linarith)]
    ring
  simp only [f, integral_add_right_eq_self, integral_const, smul_eq_mul, length]

theorem select_neighborhoods {D : ℝ → ℝ} (md : Measurable D) (ii : Integrable D)
    (nn : ∀ y, 0 ≤ D y) {S B H E : ℝ} (hs : 0 < S) (hb : 0 < B) (hh : 0 < H)
    (cost : (∫ y, D y) ≤ E) :
    ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (E / H + 2 * S * E / B) ∧
      ∀ x ∉ U, D x ≤ H ∧ neighborhoodCost D S x ≤ B := by
  obtain ⟨m, i, mass⟩ := neighborhood_cost md ii hs
  have ne := (integral_nonneg nn).trans cost
  have a := tail_volume ii nn hh
  have b := tail_volume i (fun x => integral_nonneg nn) hb
  refine ⟨_, (measurableSet_le measurable_const md).union (measurableSet_le measurable_const m),
    (measure_union_le _ _).trans ((add_le_add a b).trans ?_), ?_⟩
  · rw [ENNReal.ofReal_add (by positivity) (by positivity), mass]
    gcongr
  intro x hx
  exact ⟨le_of_not_ge fun h => hx (Or.inl h), le_of_not_ge fun h => hx (Or.inr h)⟩

end SquarePacking.WastedSpace.SharpWaste
