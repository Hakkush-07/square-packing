module

public import SquarePacking.SquareCovering.Rigidity.Current.Cutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Passing from full-tile identities to bounded owner fields -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

namespace Current

variable {n m : ℕ} {t : Fin n → UnitSquare} {L A B : ℝ} {d : TransportDirection}
  {k : Point → ℝ}

def pieceSum (t : Fin n → UnitSquare) (d : TransportDirection) (k : Point → ℝ)
    (F : Fin n → Point → ℂ) (z : Point) :=
  ∑ i, ∫ p in (d.sectionTile (t i)).closedTile, k (z - p) • F i p

/-- The discrepancy is bounded by the full multiplicity of the
discarded pieces. This includes coincident tiles and exterior pieces. -/
theorem discard (c : Covers t (rect L L)) (hl : 0 ≤ L) (d : TransportDirection)
    (hk : Tap k m A) (F : Fin n → Point → ℂ) (cf : ∀ i, Continuous (F i))
    (hb : 0 ≤ B) (bf : ∀ i p, ‖F i p‖ ≤ B)
    (P : Point → ℂ) (off : ∀ p, p ∉ rect L L → P p = 0)
    (onP : ∀ i p, d.physical p ∈ owned t L i → P p = F i p) :
    Cost (fun z => pieceSum t d k F z - act k P z) (A * (B * (n - L ^ 2))) := by
  let Q i := (d.sectionTile (t i)).closedTile
  let full (p : Point) := ∑ i, (Q i).indicator (F i) p
  let rem (p : Point) := ∑ i, (d.physical ⁻¹' remainder t L i).indicator (F i) p
  have eq (p : Point) : full p - P p = rem p := by
    have first : ∑ i, (d.physical ⁻¹' owned t L i).indicator (F i) p = P p := by
      by_cases e : p ∈ rect L L
      · obtain ⟨i, hi⟩ := mem_iUnion.mp (c.union_owned.symm ▸ (physical_rect d L p).mpr e :
          d.physical p ∈ ⋃ i, owned t L i)
        rw [Finset.sum_eq_single i, indicator_of_mem (mem_preimage.mpr hi), onP i p hi]
        · exact fun j _ ne => indicator_of_notMem
            (show p ∉ d.physical ⁻¹' owned t L j from
              fun hj => disjoint_left.mp (owned_disjoint t L ne) hj hi) _
        simp
      rw [off _ e]
      exact Finset.sum_eq_zero fun i _ => indicator_of_notMem
        (show p ∉ d.physical ⁻¹' owned t L i from
          fun h => e ((physical_rect d L p).mp (owned_subset t L i h).1)) _
    unfold full rem
    rw [← first, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold Q
    rw [d.closedTile_sectionTile, remainder, preimage_sdiff, indicator_sdiff
      (preimage_mono ((owned_subset t L i).trans inter_subset_right))]
    rfl
  have mr : Measurable rem := Finset.measurable_sum _ fun i _ =>
    (cf i).measurable.indicator (d.physical.continuous.measurable (measurable_remainder ..))
  have eb := c.integral_density hl
  have di := (physical_preserves d).integrable_comp_of_integrable eb.1
  have cost : Cost rem (B * (n - L ^ 2)) := by
    apply Cost.of_le mr.aestronglyMeasurable (di.const_mul B)
    · apply ae_of_all
      intro p
      change ‖∑ i, (d.physical ⁻¹' remainder t L i).indicator (F i) p‖ ≤
        B * excessDensity t L (d.physical p)
      rw [c.density_eq, Finset.mul_sum]
      apply (norm_sum_le ..).trans
      apply Finset.sum_le_sum
      intro i _
      by_cases h : d.physical p ∈ remainder t L i
      · rw [indicator_of_mem (mem_preimage.mpr h), indicator_of_mem h, Pi.one_apply, mul_one]
        exact bf i p
      rw [indicator_of_notMem (show p ∉ d.physical ⁻¹' remainder t L i from h),
        indicator_of_notMem h, mul_zero, norm_zero]
    · exact (integral_const_mul B _).le.trans_eq
        (congrArg (B * ·) (((physical_preserves d).integral_comp (physical_emb d)
          (excessDensity t L)).trans eb.2.1))
  have nu : 0 ≤ (n : ℝ) - L ^ 2 := by simpa [sq] using c.area_le_card hl hl
  apply (hk.apply_cost mr cost (mul_nonneg hb nu)).congr
  intro z
  rw [act_eq, act_eq]
  let T i (p : Point) := k (z - p) • F i p
  have ii (i : Fin n) : Integrable ((Q i).indicator (T i)) :=
    (hk.integrable (cf i).measurable (bf i) z).indicator
      (d.sectionTile (t i)).isClosed_closedTile.measurableSet
  have each (p : Point) : k (z - p) • full p = ∑ i, (Q i).indicator (T i) p := by
    unfold full
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by by_cases h : p ∈ Q i <;> simp [T, h]
  have fi : Integrable (fun p => k (z - p) • full p) := by
    simp_rw [each]
    exact integrable_finsetSum _ (fun i _ => ii i)
  have mp : Measurable P := by
    have mf : Measurable full := Finset.measurable_sum _ fun i _ =>
      (cf i).measurable.indicator (d.sectionTile (t i)).isClosed_closedTile.measurableSet
    have e : P = full - rem := by funext p; rw [Pi.sub_apply, ← eq, sub_sub_cancel]
    rw [e]
    exact mf.sub mr
  have bp (p : Point) : ‖P p‖ ≤ B := by
    by_cases e : p ∈ rect L L
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (c.union_owned.symm ▸ (physical_rect d L p).mpr e :
        d.physical p ∈ ⋃ i, owned t L i)
      rw [onP _ _ hi]
      exact bf _ _
    rw [off _ e, norm_zero]
    exact hb
  simp_rw [← eq, smul_sub, integral_sub fi (hk.integrable mp bp z), each]
  rw [integral_finsetSum _ (fun i _ => ii i)]
  exact congrArg (· - _) (Finset.sum_congr rfl fun i _ =>
    integral_indicator (d.sectionTile (t i)).isClosed_closedTile.measurableSet)

end Current

end Rigidity

end SquarePacking.SquareCovering
