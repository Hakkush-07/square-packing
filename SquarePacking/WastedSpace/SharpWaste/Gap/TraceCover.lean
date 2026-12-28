module

public import SquarePacking.WastedSpace.SharpWaste.Gap.LeafTrace
public import SquarePacking.WastedSpace.SharpWaste.Gap.GrowthCharges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing pair distances over physical trace windows -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real Spans

variable {n : ℕ} {L δ σ γ r l : ℝ} {P : Packing (Fin n) L L}
    (G : TransverseFlow (TransportDirection.horizontal.sectionVelocity
      (capVelocity P.pinwheelCompletion δ)) r)

/-- A section may need several boxes, with a different fitted phase
in each box. Only the windows in a single box share a phase. -/
theorem pair_trace_cover {ι : Type*} (shape : PhaseAngles P δ σ γ) (hl : 0 ≤ L)
    (hs : δ ≤ slopeCutoffAngle) (pl : 0 < l)
    (I : Finset ℕ) (c : ℕ → ℝ) (T : ℕ → Set ℝ)
    {J : Finset ι} {step : ι → ℕ} {A X : ι → Set ℝ} {w : ι → ℂ} {B : ℝ}
    (maps : MapsTo step (J : Set ι) (I : Set ℕ))
    (cover : ∀ i ∈ I, ∀ x ∈ T i, ∃ j ∈ J, step j = i ∧ x ∈ A j)
    (ma : ∀ j ∈ J, MeasurableSet (A j)) (mx : ∀ j ∈ J, MeasurableSet (X j))
    (padded : ∀ j ∈ J, ∀ x ∈ A j, ∀ t ∈ Icc 0 l, x + t ∈ X j)
    (inside : ∀ j ∈ J, ∀ t ∈ X j, onLeaf G (c (step j)) t ∈ rect L L)
    (unit : ∀ j ∈ J, ‖w j‖ = 1)
    (price : (∑ j ∈ J, ∫ t in X j,
      affineError P.tile (highFrame γ) (w j) (onLeaf G (c (step j)) t)) ≤ B) :
    (∑ i ∈ I, ∫⁻ x in T i, ENNReal.ofReal
      (pairMean (leafCharacter P G γ (c i)) (offsetPairs l) x)) ≤
      2 * ENNReal.ofReal B +
        ENNReal.ofReal (4 * π * |γ| ^ 3 * l) * ∑ j ∈ J, volume (A j) := by
  classical
  let f := fun j t => affineError P.tile (highFrame γ) (w j) (onLeaf G (c (step j)) t)
  let D := fun i x => ENNReal.ofReal (pairMean (leafCharacter P G γ (c i)) (offsetPairs l) x)
  have first : (∑ i ∈ I, ∫⁻ x in T i, D i x) ≤
      ∑ j ∈ J, ∫⁻ x in A j, D (step j) x := by
    rw [← Finset.sum_fiberwise_of_maps_to maps]
    apply Finset.sum_le_sum
    intro i hi
    have sub : T i ⊆ ⋃ j ∈ J.filter (fun j => step j = i), A j := by
      intro x hx
      obtain ⟨j,hj,eq,mem⟩ := cover i hi x hx
      exact mem_iUnion₂.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,eq⟩,mem⟩
    apply (lintegral_mono_set sub).trans
    apply (NodeChain.union_integral ..).trans_eq
    exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
  have charge (j) (hj : j ∈ J) :
      (∫⁻ x in A j, D (step j) x) ≤ 2 * ENNReal.ofReal (∫ t in X j, f j t) +
        ENNReal.ofReal (4 * π * |γ| ^ 3 * l) * volume (A j) := by
    have m : Measurable (f j) :=
      (measurable_affineError P.disjoint _ _).comp
        (measurable_id'.prodMk (G.continuous_trajectory (c (step j))).measurable)
    have board : X j ⊆ Icc 0 L := fun t ht => (inside j hj t ht).1
    have fin := ne_top_of_le_ne_top (isCompact_Icc.measure_ne_top (μ := volume))
      (measure_mono board)
    have int : IntegrableOn (f j) (X j) := by
      apply (integrableOn_const (C := 1 + ‖w j‖) fin).mono' m.aestronglyMeasurable
      refine ae_of_all _ fun t => ?_
      unfold f
      rw [affineError_eq,Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le ..).trans_eq (by rw [norm_rotatedPhase])
    rw [ofReal_integral_eq_lintegral_ofReal int (ae_of_all _ fun _ => norm_nonneg _)]
    exact leaf_pair_trace G shape hl hs pl _ (ma j hj) (mx j hj) (padded j hj)
      (inside j hj) (unit j hj)
  apply (first.trans (Finset.sum_le_sum charge)).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← ENNReal.ofReal_sum_of_nonneg (fun j _ => show 0 ≤ ∫ t in X j, f j t from
      integral_nonneg fun _ => norm_nonneg _)]
  exact add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal price) _) le_rfl

end SquarePacking.WastedSpace.SharpWaste.Gap
