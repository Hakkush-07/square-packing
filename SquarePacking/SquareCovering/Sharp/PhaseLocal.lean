module

public import SquarePacking.SquareCovering.Sharp.Phase
public import SquarePacking.Transport.PhaseIntegral
import Mathlib.Tactic.Linarith

/-! # Local finiteness and continuity across tile ends -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open Rigidity.Current

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s l r : ℝ}
  {d : TransportDirection} {p : Point}

private theorem jump_continuous (q : UnitSquare) (avoid : p ∉ q.lateralEdges) :
    ContinuousAt (q.closedTile.indicator (jump q)) p := by
  by_cases hit : p ∈ q.closedTile
  · by_cases inside : p ∈ q.openTile
    · apply (continuous_jump q).continuousAt.congr
      filter_upwards [q.isOpen_openTile.mem_nhds inside] with z hz
      exact (indicator_of_mem (q.openTile_subset_closedTile hz) _).symm
    have e : jump q p = 0 := by
      apply sub_eq_zero.mpr
      apply q.verticalPhase_on_end
      have hu : |(q.coord p).1| < 1 / 2 :=
        lt_of_le_of_ne (abs_le.mpr hit.1) fun e => avoid ((q.mem_lateralEdges_iff p).mpr
          ⟨e, abs_le.mpr hit.2⟩)
      have hv : (q.coord p).2 ∉ Ioo (-(1 / 2)) (1 / 2) := fun h => inside ⟨abs_lt.mp hu, h⟩
      rcases lt_or_eq_of_le hit.2.1 with h | h
      · exact Or.inr (hit.2.2.eq_of_not_lt fun h' => hv ⟨h, h'⟩)
      · exact Or.inl (by linarith)
    rw [ContinuousAt, indicator_of_mem hit, e, tendsto_zero_iff_norm_tendsto_zero]
    have hj := (continuous_jump q).norm.tendsto p
    rw [e, norm_zero] at hj
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hj
    · exact fun _ => norm_nonneg _
    intro z
    by_cases h : z ∈ q.closedTile <;> simp [h]
  apply (continuousAt_const (y := (0 : ℂ))).congr
  filter_upwards [q.isClosed_closedTile.isOpen_compl.mem_nhds hit] with z hz
  exact (indicator_of_notMem hz _).symm

theorem phase_continuous (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (avoid : ∀ i, p ∉ (d.sectionTile (complete t L i)).lateralEdges) :
    ContinuousAt (fullPhase d (complete t L)) p := by
  obtain ⟨a, _, _, bound⟩ := completed_count c hl opt (d.physical p) zero_le_one
  let q := d.sectionTile ∘ complete t L
  let g i := (q i).closedTile.indicator (jump (q i))
  have h : ContinuousAt (fun z => ∑ i ∈ a, g i z) p :=
    tendsto_finsetSum (f := g) (a := fun i => g i p) a fun i _ => jump_continuous _ (avoid i)
  apply ((continuous_gridPhase.comp continuous_snd).continuousAt.add h).congr
  filter_upwards [((isOpen_disk (d.physical p) 1).preimage d.physical.continuous).mem_nhds
    (show d.physical p ∈ disk (d.physical p) 1 from Metric.mem_ball_self zero_lt_one)] with z hz
  unfold fullPhase
  rw [tsum_eq_sum (s := a)]
  · rfl
  intro i hi
  apply indicator_of_notMem
  rw [d.closedTile_sectionTile]
  exact fun hit => hi (bound i _ hz hit)

/-- In a neighborhood free of tile boundaries the entire list of summands
is fixed. No choices of owners occur in this assertion. -/
theorem stable_incidence (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    {a : Finset (Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ)))}
    (mem : ∀ i, i ∈ a ↔ p ∈ (complete t L i).closedTile)
    (inside : ∀ i ∈ a, p ∈ (complete t L i).openTile) :
    ∀ᶠ z in 𝓝 p, ∀ i, i ∈ a ↔ z ∈ (complete t L i).closedTile := by
  obtain ⟨b, _, _, bound⟩ := completed_count c hl opt p zero_le_one
  have one (i) : ∀ᶠ z in 𝓝 p, i ∈ a ↔ z ∈ (complete t L i).closedTile := by
    by_cases h : i ∈ a
    · filter_upwards [(complete t L i).isOpen_openTile.mem_nhds (inside i h)] with z hz
      exact iff_of_true h ((complete t L i).openTile_subset_closedTile hz)
    have out : p ∉ (complete t L i).closedTile := mt (mem i).mpr h
    filter_upwards [(complete t L i).isClosed_closedTile.isOpen_compl.mem_nhds out] with z hz
    exact iff_of_false h hz
  have good : ∀ᶠ z in 𝓝 p, ∀ i ∈ b, i ∈ a ↔ z ∈ (complete t L i).closedTile :=
    (eventually_all_finset b).mpr fun i _ => one i
  have self : p ∈ disk p 1 := Metric.mem_ball_self zero_lt_one
  filter_upwards [good, (isOpen_disk p 1).mem_nhds self] with z hz near i
  exact ⟨fun hi => (hz i (bound i _ self ((mem i).mp hi))).mp hi,
    fun hit => (hz i (bound i _ near hit)).mpr hit⟩

end SquarePacking.SquareCovering.Sharp
