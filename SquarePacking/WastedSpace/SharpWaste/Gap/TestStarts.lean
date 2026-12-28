module

public import SquarePacking.WastedSpace.SharpWaste.Gap.StartCuts
public import SquarePacking.WastedSpace.SharpWaste.Gap.FinalExclusions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The same measurable starts for both width estimates -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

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

private theorem interior_measurable {J : Set ℝ} (conn : OrdConnected J)
    {w m : ℝ} (nw : 0 ≤ w) (nm : 0 ≤ m) :
    MeasurableSet {z | Icc (z - m) (z + w + m) ⊆ J} := by
  have eq : {z | Icc (z - m) (z + w + m) ⊆ J} =
      ((fun z : ℝ => z - m) ⁻¹' J) ∩ ((fun z : ℝ => z + w + m) ⁻¹' J) := by
    ext z
    have le : z - m ≤ z + w + m := by linarith
    exact ⟨fun h => ⟨h (left_mem_Icc.mpr le),h (right_mem_Icc.mpr le)⟩,
      fun h => conn.out h.1 h.2⟩
  rw [eq]
  exact (conn.measurableSet.preimage (measurable_id.sub_const m)).inter
    (conn.measurableSet.preimage ((measurable_id.add_const w).add_const m))

/-- Use the entire intersection. The window must fit in the final
pullback, and its transported start must have the final margins. -/
def testStarts (pad m w : ℝ) (i : ℕ) :=
  let T := carryX (f true).flow (f false).flow (Msh.labelsAt i) (Msh.labelsAt (i + g))
  (Msh.trimmed pad w i (i + g) ∩ {z | Icc z (z + w) ⊆ Msh.blockRun i g}) ∩
    T ⁻¹' {z | Icc (z - m) (z + w + m) ⊆ (Msh.intervals (i + g)).run side}

theorem testStarts_measurable (pair : TransversePair (f true).flow (f false).flow)
    {m w : ℝ} (nw : 0 ≤ w) (nm : 0 ≤ m) (pad : ℝ) (i : ℕ) :
    MeasurableSet (Msh.testStarts pad m w i) := by
  have run : OrdConnected (Msh.blockRun i g) := (Msh.intervals _).pull_interval pair _ _ _
  have initial := interior_measurable run nw (le_refl (0 : ℝ))
  simp only [sub_zero,add_zero] at initial
  exact ((Msh.trimmed_measurable pair w nw pad i (i + g)).inter initial).inter
    ((interior_measurable ((Msh.intervals _).interval side) nw nm).preimage
      (pair.carry_mono _ _).monotone.measurable)

/-- Excluding the two edge zones guarantees constant membership on
each window, whether the endpoints of a run are included or excluded. -/
theorem off_edge {J : Set ℝ} (conn : OrdConnected J)
    (bounds : BddBelow J ∧ BddAbove J) {w z : ℝ} (nw : 0 ≤ w)
    (away : z ∉ edgeZone J w) : ∀ u ∈ Icc z (z + w), u ∈ J ↔ z ∈ J := by
  rintro u ⟨lo,hi⟩
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) w := ⟨le_rfl,nw⟩
  have hu : u - z ∈ Icc (0 : ℝ) w := ⟨by linarith,by linarith⟩
  constructor
  · intro hit
    by_contra miss
    exact away (edge_hit conn bounds.1 bounds.2 hu hz
      (by rwa [add_sub_cancel]) (by rwa [add_zero]))
  intro hit
  by_contra miss
  exact away (edge_hit conn bounds.1 bounds.2 hz hu
    (by rwa [add_zero]) (by rwa [add_sub_cancel]))

/-- Once the initial and terminal exceptions have been excluded, no
further choice of a side of the expanding interval is necessary. -/
theorem testStarts_cover (pair : TransversePair (f true).flow (f false).flow)
    (hy : y ∈ Icc 0 L) (na : 0 ≤ velocity a x) (small : velocity a x ≤ 1 / 4)
    (slow : ∀ z, |TransportDirection.vertical.sectionVelocity
      (capVelocity P.pinwheelCompletion δ) z| ≤ velocity a x)
    {w pad m : ℝ} (np : 0 ≤ pad) (nw : 0 ≤ w) (i : ℕ) {U : Set ℝ}
    (good : ∀ z ∈ (Msh.intervals (i + g)).run side, z ∉ U →
      crossingLabel (f false).flow (f true).flow (Msh.labelsAt (i + g)) z ∈ Msh.labels ∧
      Icc (z - m) (z + w + m) ⊆ (Msh.intervals (i + g)).run side) :
    let e := edge (f false).flow (velocity a x) pad (Msh.labelsAt i) (Msh.labelsAt (i + g))
    let T := carryX (f true).flow (f false).flow (Msh.labelsAt i) (Msh.labelsAt (i + g))
    Msh.blockRun i g \ Msh.blockRun i 0 ⊆ Msh.testStarts pad m w i ∪
      ((((windowCut e w 0 ∪ windowCut e w L) ∪ windowCut e w y) ∪
        (edgeZone (Msh.blockRun i 0) w ∪ edgeZone (Msh.blockRun i g) w)) ∪ T ⁻¹' U) := by
  intro e T
  rintro z ⟨hit,miss⟩
  apply or_iff_not_imp_right.mpr
  intro clean
  obtain ⟨left,last⟩ := not_or.mp clean
  obtain ⟨away,ends⟩ := not_or.mp left
  have same (k : ℕ) (out : z ∉ edgeZone (Msh.blockRun i k) w) :=
    off_edge (J := Msh.blockRun i k) ((Msh.intervals _).pull_interval pair _ _ side)
      ((Msh.intervals _).pull_bounds pair hy _ _ side) nw out
  obtain ⟨label,deep⟩ := good (T z) hit last
  have origin : crossingLabel (f false).flow (f true).flow (Msh.labelsAt i) z ∈
      Msh.labels := by
    simpa only [T,carryX,Function.comp_apply,pair.leaf_label] using label
  have off : ∀ u ∈ Icc z (z + w), u ∉ (Msh.intervals i).run side := by
    rw [← Msh.initial_run pair]
    exact fun u hu mem => miss ((same 0 (not_or.mp ends).1 u hu).mp mem)
  exact ⟨⟨Msh.eligible_start pair hy na small slow np nw hit off origin away,
    fun u hu => (same g (not_or.mp ends).2 u hu).mpr hit⟩,deep⟩

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
