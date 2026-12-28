module

public import SquarePacking.Covering.Separation
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Fractional packing duality on the open board

Compactness is applied on the closed board. The tests are closed and lie
strictly inside, so boundary mass can be discarded after taking the limit.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace SquarePacking.Covering

private def constraint (q : UnitSquare) : Set (FiniteMeasure Point) :=
  {μ | 1 ≤ (μ : Measure Point) q.closedTile}

private theorem closed_constraint (q : UnitSquare) : IsClosed (constraint q) := by
  apply isClosed_iff_forall_filter.mpr
  intro μ F hF hs hx
  have ht : Tendsto id F (𝓝 μ) := hx
  have lim := FiniteMeasure.limsup_measure_closed_le_of_tendsto ht q.isClosed_closedTile
  have ev : ∀ᶠ ν : FiniteMeasure Point in F, 1 ≤ (ν : Measure Point) q.closedTile :=
    le_principal_iff.mp hs
  exact (le_limsup_of_frequently_le ev.frequently).trans lim

variable {L : ℝ} {Θ : Set Real.Angle}

private theorem positive_capacity (hL : 0 ≤ L) (ne : (tests L Θ).Nonempty) :
    0 < capacity L Θ := by
  obtain ⟨q, hq⟩ := ne
  refine lt_of_lt_of_le zero_lt_one (le_csSup (weights_bddAbove hL Θ) ?_)
  refine ⟨Fin 1, inferInstance, fun _ => q, fun _ => 1, fun _ => hq,
    ⟨fun _ => zero_le_one, ?_⟩, by simp⟩
  intro x
  by_cases h : x ∈ q.closedTile <;> simp [h]

private theorem cover_at_capacity (hL : 0 ≤ L) (ne : (tests L Θ).Nonempty) :
    ∃ μ : Measure Point, IsFiniteMeasure μ ∧ Covers L Θ μ ∧ μ.real (board L) ≤ capacity L Θ := by
  let B := capacity L Θ
  have pos : 0 < B := positive_capacity hL ne
  have compact := isCompact_setOfPred_finiteMeasure_le_of_isCompact B.toNNReal
    (show IsCompact (rect L L) from isCompact_Icc.prod isCompact_Icc)
  have inside : board L ⊆ rect L L := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have finite (s : Finset (tests L Θ)) :
      ({μ : FiniteMeasure Point | μ.mass ≤ B.toNNReal ∧ μ (rect L L)ᶜ = 0} ∩
        ⋂ i ∈ s, constraint i.val).Nonempty := by
    let q (i : s) := i.val.val
    have legal (i : s) : q i ∈ tests L Θ := i.val.property
    have out : ∃ p, ∀ i, p ∉ (q i).closedTile := by
      refine ⟨(0, 0), fun i hi => ?_⟩
      exact lt_irrefl (0 : ℝ) ((legal i).1 hi).1.1
    obtain ⟨μ, fin, total, cover⟩ := finite_cover q pos out fun a h =>
      le_csSup (weights_bddAbove hL Θ) ⟨s, inferInstance, q, a, legal, h, rfl⟩
    let ν : FiniteMeasure Point := ⟨μ.restrict (board L), inferInstance⟩
    refine ⟨ν, ⟨?_, ?_⟩, mem_iInter₂.mpr fun i hi => ?_⟩
    · change (μ.restrict (board L) univ).toNNReal ≤ B.toNNReal
      rw [Measure.restrict_apply_univ]
      exact Real.toNNReal_le_toNNReal ((measureReal_mono (μ := μ) (subset_univ (board L))).trans_eq
        total) |>.trans' (by simp [measureReal_def])
    · rw [FiniteMeasure.null_iff_toMeasure_null]
      change μ.restrict (board L) (rect L L)ᶜ = 0
      rw [Measure.restrict_apply (show IsClosed (rect L L) from
        isClosed_Icc.prod isClosed_Icc).measurableSet.compl,
        show (rect L L)ᶜ ∩ board L = ∅ from
          eq_empty_of_forall_notMem fun _ h => h.1 (inside h.2), measure_empty]
    · change 1 ≤ μ.restrict (board L) i.val.closedTile
      rw [Measure.restrict_apply i.val.isClosed_closedTile.measurableSet,
        inter_eq_self_of_subset_left i.property.1]
      simpa [measureReal_def] using ENNReal.ofReal_le_ofReal (cover ⟨i, hi⟩)
  obtain ⟨μ, ⟨mass, _⟩, all⟩ :=
    compact.inter_iInter_nonempty (fun i : tests L Θ => constraint i.val)
      (fun i => closed_constraint i.val) finite
  refine ⟨μ, inferInstance, ?_, (measureReal_mono (subset_univ _)).trans ?_⟩
  · intro q hq
    have one : 1 ≤ (μ : Measure Point) q.closedTile := mem_iInter.mp all ⟨q, hq⟩
    simpa only [ENNReal.toReal_one, measureReal_def] using
      ENNReal.toReal_mono (measure_ne_top _ _) one
  · have le := NNReal.coe_le_coe.mpr mass
    rw [Real.coe_toNNReal _ pos.le] at le
    exact le

/-- No compactness of the pose space is needed. The *cover* attains its minimum.
The packing side of the duality is a supremum over finite families. -/
theorem capacity_mem_costs (hL : 0 ≤ L) (Θ : Set Real.Angle) : capacity L Θ ∈ costs L Θ := by
  have lower : ∀ c ∈ costs L Θ, capacity L Θ ≤ c :=
    fun _ hc => csSup_le ⟨0, zero_mem_weights L Θ⟩ fun _ hw => weight_le_cost hw hc
  suffices ∃ μ : Measure Point, IsFiniteMeasure μ ∧ Covers L Θ μ ∧
      μ.real (board L) ≤ capacity L Θ by
    obtain ⟨μ, fin, cov, le⟩ := this
    exact ⟨μ, fin, cov, le.antisymm (lower _ ⟨μ, fin, cov, rfl⟩)⟩
  by_cases ne : (tests L Θ).Nonempty
  · exact cover_at_capacity hL ne
  · refine ⟨0, inferInstance, fun q hq => (ne ⟨q, hq⟩).elim, ?_⟩
    simpa [capacity] using le_csSup (weights_bddAbove hL Θ) (zero_mem_weights L Θ)

theorem duality (hL : 0 ≤ L) (Θ : Set Real.Angle) : capacity L Θ = budget L Θ :=
  (weak_duality hL Θ).antisymm (csInf_le (costs_bddBelow L Θ) (capacity_mem_costs hL Θ))

theorem minimum_cover (hL : 0 ≤ L) (Θ : Set Real.Angle) :
    IsLeast (costs L Θ) (budget L Θ) := by
  have mem := capacity_mem_costs hL Θ
  rw [duality hL Θ] at mem
  exact ⟨mem, fun _ hc => csInf_le (costs_bddBelow L Θ) hc⟩

theorem exists_near_capacity (hL : 0 ≤ L) (Θ : Set Real.Angle) {ε : ℝ} (he : 0 < ε) :
    ∃ a ∈ weights L Θ, budget L Θ - ε < a := by
  rw [← duality hL Θ]
  exact exists_lt_of_lt_csSup ⟨0, zero_mem_weights L Θ⟩ (sub_lt_self _ he)

end SquarePacking.Covering
