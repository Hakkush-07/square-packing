module

public import SquarePacking.Piercing.Planar.Periodic.Separation

/-! # Periods of a measurable fundamental domain are discrete

A compact subset of positive measure overlaps all sufficiently close
translates in positive measure. A nonzero period would contradict the
almost disjointness required of a fundamental domain.
-/

@[expose] public section
namespace SquarePacking.Piercing.Planar

open HypercubePacking MeasureTheory Set Filter Topology
open scoped Pointwise

theorem exists_period_gap (P : PeriodicCover 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : P.periods, ‖u.val‖ < δ → u = 0 := by
  obtain ⟨A,hA,mA,eA⟩ := P.fundamental.nullMeasurableSet.exists_measurable_subset_ae_eq
  have vol : volume A = volume P.cell := measure_congr eA
  obtain ⟨K,sub,comp,pos⟩ := mA.exists_lt_isCompact_of_ne_top
    (vol ▸ P.finite.ne : volume A ≠ ⊤) (by rw [vol]; exact P.positive : 0 < volume A)
  have h := eventually_nhds_zero_measure_vadd_sdiff_lt (μ := volume) comp comp.isClosed pos.ne'
  obtain ⟨δ,hδ,small⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ,hδ,fun u hu => ?_⟩
  by_contra ne
  have dis : AEDisjoint volume (u.val +ᵥ P.cell) P.cell := by
    have a : AEDisjoint volume (u +ᵥ P.cell) ((0 : P.periods) +ᵥ P.cell) :=
      P.fundamental.aedisjoint ne
    rw [zero_vadd] at a
    exact a
  have inc : K ⊆ P.cell := sub.trans hA
  have d : AEDisjoint volume (u.val +ᵥ K) K :=
    dis.mono (image_mono inc) inc
  have lt : volume ((u.val +ᵥ K) \ K) < volume K :=
    small (show u.val ∈ Metric.ball 0 δ by simpa using hu)
  rw [d.measure_sdiff_left, measure_vadd] at lt
  exact lt.false

theorem periods_discrete (P : PeriodicCover 2) : DiscreteTopology P.periods := by
  obtain ⟨δ,hδ,small⟩ := exists_period_gap P
  have eq : Metric.ball (0 : P.periods) δ = {0} := by
    ext u
    rw [Metric.mem_ball, dist_zero_right, mem_singleton_iff]
    exact ⟨small u, fun h => by simpa [h] using hδ⟩
  rw [discreteTopology_iff_isOpen_singleton_zero, ← eq]
  exact Metric.isOpen_ball

end SquarePacking.Piercing.Planar
