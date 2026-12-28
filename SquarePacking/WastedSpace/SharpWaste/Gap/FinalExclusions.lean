module

public import SquarePacking.WastedSpace.SharpWaste.Gap.GridBalance
public import SquarePacking.WastedSpace.SharpWaste.Gap.ResetWindow
public import SquarePacking.WastedSpace.SharpWaste.Gap.HistoryTurns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Removing the terminal exceptions once per expansion -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

/-- The change in mass is charged once, even when several exceptional
sets have been combined on the destination leaf. -/
theorem carry_preimage_width {v w : Point → ℝ} {s r : ℝ}
    {F : TransverseFlow v s} {G : TransverseFlow w r} (pair : TransversePair F G)
    (a b : ℝ) {U : Set ℝ} (mu : MeasurableSet U) :
    volume (carryX F G a b ⁻¹' U) ≤ 2 * volume U + ∫⁻ z, leafFlux F G a b z := by
  have meas := (pair.carry_mono a b).monotone.measurable mu
  apply (pair.mass_bounds a meas pair.symm.slow).1.trans
  have eq : leafX F G a ⁻¹' (carryX F G a b ⁻¹' U) = leafX F G b ⁻¹' U := by
    ext z
    simp only [mem_preimage,carryX,Function.comp_apply,pair.leaf_label]
  rw [leafMass,eq]
  exact (pair.transport_cost a b _).trans (add_le_add (pair.mass_upper b mu) le_rfl)

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {p q S η y B τ a : ℝ}
variable {side : Bool} {l u t short E v e b allowance : ℝ} {g stride d : ℕ}
    {ok : ℝ → Prop}
    (Msh : BandMesh f R false side p q y l u B (η * x ^ 24) (τ * x ^ 12) t
      short S η E g stride (stride * d) v e (a / x ^ 12) b allowance ok)

open CoverGrid

namespace BandMesh

/-- At the last observation, a high point off both exceptions has its
transverse label in the fixed set. Remove the two margins on this same
leaf before pulling anything back to the start of the block. -/
theorem terminal_exclusions (hy : y ∈ Icc 0 L) (nt : 0 ≤ τ)
    {m w : ℝ} (nm : 0 ≤ m) (nw : 0 ≤ w) {j : ℕ} (hj : j ≤ Msh.nodes.m) :
    ∃ U : Set ℝ, MeasurableSet U ∧
      volume U ≤ ENNReal.ofReal (2 * (τ * x ^ 12) + 2 * (w + 2 * m)) ∧
      ∀ z ∈ (Msh.intervals j).run side, z ∉ U →
        crossingLabel (f false).flow (f true).flow (Msh.labelsAt j) z ∈ Msh.labels ∧
        Icc (z - m) (z + w + m) ⊆ (Msh.intervals j).run side := by
  obtain ⟨board,_,_,W,mw,cw,follows,_⟩ := (Msh.retained j).2
  let R := (Msh.intervals j).run side
  let B := (fun z : ℝ => z - m) ⁻¹' edgeZone R (w + 2 * m)
  have rm : R ⊆ Icc 0 L := by
    unfold R
    cases side
    · exact (Msh.intervals j).below.trans (Icc_subset_Icc le_rfl hy.2)
    exact (Msh.intervals j).above.trans (Icc_subset_Icc hy.1 le_rfl)
  have bm : MeasurableSet B := (measurableSet_Icc.union measurableSet_Icc).preimage
    (measurable_id.sub_const m)
  refine ⟨(W ∪ (Msh.intervals j).bad) ∪ B,
    (mw.union (Msh.intervals j).measurable).union bm,?_,?_⟩
  · have bound : volume B ≤ ENNReal.ofReal (2 * (w + 2 * m)) := by
      unfold B
      rw [show (fun z : ℝ => z - m) = (· + -m) by ext; ring,measure_preimage_add_right]
      exact edgeZone_volume R (by positivity)
    apply (measure_union_le ..).trans
    rw [ENNReal.ofReal_add (by positivity) (by positivity),two_mul (τ * x ^ 12),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add ((measure_union_le ..).trans
      (add_le_add cw (Msh.intervals j).small)) bound
  intro z hit clean
  have good := not_or.mp clean
  have agree := not_or.mp good.1
  have hz := rm hit
  constructor
  · have high' : z ∈ (Msh.intervals j).run false ∪ (Msh.intervals j).run true := by
      cases side
      · exact Or.inl hit
      exact Or.inr hit
    have eq := (Msh.matched j hj).2.1 z hz agree.2
    rw [indicator_of_mem high'] at eq
    exact (follows z hz agree.1 ⟨board z hz,hz⟩).1.2 eq
  by_contra bad
  obtain ⟨u,⟨lo,hi⟩,miss⟩ := not_subset.mp bad
  apply good.2
  exact edge_hit ((Msh.intervals j).interval side) (bddBelow_Icc.mono rm)
    (bddAbove_Icc.mono rm) (show m ∈ Icc (0 : ℝ) (w + 2 * m) from ⟨nm,by linarith⟩)
    (show u - (z - m) ∈ Icc (0 : ℝ) (w + 2 * m) from ⟨by linarith,by linarith⟩)
    (by rwa [sub_add_cancel] : z - m + m ∈ (Msh.intervals j).run side)
    (by rwa [add_sub_cancel] : z - m + (u - (z - m)) ∉ (Msh.intervals j).run side)


end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
