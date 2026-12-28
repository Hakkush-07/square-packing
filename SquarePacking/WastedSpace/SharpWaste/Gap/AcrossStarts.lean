module

public import SquarePacking.WastedSpace.SharpWaste.Gap.AcrossGains
public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pulling return windows across the preceding gap -/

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

variable {pad m w : ℝ} {i : ℕ}

/-- A start can be lost near a wall, the central cut, either of the two
future interval boundaries, or the margin of the initial interval. -/
def gapEdges (pad m w : ℝ) (i : ℕ) :=
  let E := edge (f false).flow (velocity a x) pad (Msh.labelsAt i) (Msh.labelsAt (i + 1))
  ((outerStrips L y w E ∪ edgeZone (Msh.blockRun i 1) w) ∪
    edgeZone (Msh.blockRun i (1 + g)) w) ∪
    (fun z : ℝ => z - m) ⁻¹' edgeZone ((Msh.intervals i).run side) (w + 2 * m)

theorem gapEdges_measurable (pad m w : ℝ) (i : ℕ) :
    MeasurableSet (Msh.gapEdges pad m w i) := by
  have zone (I : Set ℝ) (r : ℝ) : MeasurableSet (edgeZone I r) :=
    measurableSet_Icc.union measurableSet_Icc
  exact (((outerStrips_measurable ..).union (zone _ _)).union (zone _ _)).union
    ((zone _ _).preimage (measurable_id.sub_const m))

theorem gapEdges_volume (nm : 0 ≤ m) (nw : 0 ≤ w) (na : 0 ≤ velocity a x)
    (np : 0 ≤ pad) (i : ℕ) :
    let E := edge (f false).flow (velocity a x) pad (Msh.labelsAt i) (Msh.labelsAt (i + 1))
    volume (Msh.gapEdges pad m w i) ≤ ENNReal.ofReal (E 0 + E L + 2 * E y + 8 * w + 4 * m) := by
  intro E
  have ne (q) : 0 ≤ E q := by unfold E CoverGrid.edge height; positivity
  unfold gapEdges
  apply (measure_union_le ..).trans
  rw [show (fun z : ℝ => z - m) = (· + -m) by ext; ring,measure_preimage_add_right]
  apply (add_le_add ((measure_union_le ..).trans
    (add_le_add ((measure_union_le ..).trans
      (add_le_add (outerStrips_volume L y nw ne) (edgeZone_volume _ nw)))
        (edgeZone_volume _ nw))) (edgeZone_volume _ (by positivity))).trans
  have := ne 0
  have := ne L
  have := ne y
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- High before and after the gap, off at the far end of the next block.
All tests here are in the coordinates before the gap. -/
def across (pad m w : ℝ) (i : ℕ) :=
  (((Msh.intervals i).run side \ Msh.blockRun i (1 + g)) ∩ Msh.blockRun i 1) \
    Msh.gapEdges pad m w i

theorem across_measurable (pair : TransversePair (f true).flow (f false).flow)
    (pad m w : ℝ) (i : ℕ) : MeasurableSet (Msh.across pad m w i) := by
  have run (j) : MeasurableSet (Msh.blockRun i j) :=
    ((Msh.intervals _).pull_interval pair _ _ side).measurableSet
  exact ((((Msh.intervals i).interval side).measurableSet.diff (run _)).inter
    (run _)).diff (Msh.gapEdges_measurable ..)

theorem across_sub (hy : y ∈ Icc 0 L) (nm : 0 ≤ m) (nw : 0 ≤ w) (pad : ℝ) (i : ℕ) :
    Msh.across pad m w i ⊆ Msh.returnCore m w i (i + (1 + g)) := by
  rintro z ⟨⟨⟨hit,out⟩,_⟩,good⟩
  refine ⟨?_,out⟩
  by_contra bad
  obtain ⟨u,⟨lo,hi⟩,miss⟩ := not_subset.mp bad
  have board : (Msh.intervals i).run side ⊆ Icc 0 L := by
    cases side
    · exact (Msh.intervals i).below.trans (Icc_subset_Icc le_rfl hy.2)
    exact (Msh.intervals i).above.trans (Icc_subset_Icc hy.1 le_rfl)
  apply good
  right
  exact edge_hit ((Msh.intervals i).interval side) (bddBelow_Icc.mono board)
    (bddAbove_Icc.mono board) (show m ∈ Icc (0 : ℝ) (w + 2 * m) from ⟨nm,by linarith⟩)
    (show u - (z - m) ∈ Icc (0 : ℝ) (w + 2 * m) from ⟨by linarith,by linarith⟩)
    (by rwa [sub_add_cancel] : z - m + m ∈ (Msh.intervals i).run side)
    (by rwa [add_sub_cancel] : z - m + (u - (z - m)) ∉ (Msh.intervals i).run side)

theorem across_end (pair : TransversePair (f true).flow (f false).flow) (i : ℕ) (z : ℝ) :
    carryX (f true).flow (f false).flow (Msh.labelsAt i) (Msh.labelsAt (i + 1)) z ∈
      Msh.blockRun (i + 1) g ↔ z ∈ Msh.blockRun i (1 + g) := by
  let F := (f true).flow
  let G := (f false).flow
  let c := Msh.labelsAt
  change carryX F G (c (i + 1)) (c (i + 1 + g)) (carryX F G (c i) (c (i + 1)) z) ∈
    (Msh.intervals (i + 1 + g)).run side ↔ carryX F G (c i) (c (i + (1 + g))) z ∈
      (Msh.intervals (i + (1 + g))).run side
  simp only [carryX,Function.comp_apply,F,G,pair.leaf_label,Nat.add_assoc]

/-- Pulling back an arrival loses only newly high points or the listed
boundary zones. The latter are charged in their original coordinates. -/
theorem across_cover (pair : TransversePair (f true).flow (f false).flow)
    (hy : y ∈ Icc 0 L) (nm : 0 ≤ m) (nw : 0 ≤ w) (pad : ℝ) (i : ℕ) :
    let F := (f true).flow
    let G := (f false).flow
    let c := Msh.labelsAt
    let T := carryX F G (c i) (c (i + 1))
    Msh.returnCore m w (i + 1) (i + 1 + g) \ T '' Msh.across pad m w i ⊆
      Msh.newHigh i ∪ T '' (Msh.crossingDomain i (i + 1) ∩ Msh.gapEdges pad m w i) := by
  rintro F G c T q ⟨hq,miss⟩
  let z := carryX F G (c (i + 1)) (c i) q
  have inv : T z = q := pair.carry_undo _ _ _
  obtain ⟨hit,off⟩ := Msh.core_sub nm nw _ _ hq
  by_cases hz : z ∈ (Msh.intervals i).run side
  · have board : z ∈ Icc 0 L := by
      cases side
      · exact Icc_subset_Icc le_rfl hy.2 ((Msh.intervals i).below hz)
      exact Icc_subset_Icc hy.1 le_rfl ((Msh.intervals i).above hz)
    have domain : z ∈ Msh.crossingDomain i (i + 1) :=
      ⟨board,show T z ∈ Icc 0 L from inv.symm ▸ Msh.return_domain hy nm nw _ _ hq⟩
    have skip : z ∉ Msh.blockRun i (1 + g) := by
      rw [← Msh.across_end pair]
      change T z ∉ Msh.blockRun (i + 1) g
      rwa [inv]
    have on : z ∈ Msh.blockRun i 1 := show T z ∈ (Msh.intervals (i + 1)).run side from
      inv.symm ▸ hit
    exact .inr ⟨z,⟨domain,Classical.byContradiction fun good =>
      miss ⟨z,⟨⟨⟨hz,skip⟩,on⟩,good⟩,inv⟩⟩,inv⟩
  exact .inl ⟨hit,hz⟩

theorem across_points (pair : TransversePair (f true).flow (f false).flow)
    (hy : y ∈ Icc 0 L) (nm : 0 ≤ m) (nw : 0 ≤ w) (pad : ℝ) (i : ℕ) :
    let X := windowPoints w (Msh.across pad m w i)
    let T := carryX (f true).flow (f false).flow (Msh.labelsAt i) (Msh.labelsAt (i + 1))
    X ⊆ (Msh.intervals i).run side \ Msh.blockRun i (1 + g) ∧
      T '' X ⊆ (Msh.intervals (i + 1)).run side \ Msh.blockRun (i + 1) g := by
  intro X T
  have same (j : ℕ) {z u : ℝ} (out : z ∉ edgeZone (Msh.blockRun i j) w)
      (hu : u ∈ Icc 0 w) : z + u ∈ Msh.blockRun i j ↔ z ∈ Msh.blockRun i j := by
    have bounds := (Msh.intervals (i + j)).pull_bounds pair hy (Msh.labelsAt i)
      (Msh.labelsAt (i + j)) side
    have interval : OrdConnected (Msh.blockRun i j) :=
      (Msh.intervals _).pull_interval pair _ _ side
    have zero := left_mem_Icc.mpr nw
    constructor
    · exact fun h => Classical.byContradiction fun miss =>
        out (edge_hit interval bounds.1 bounds.2 hu zero h (by simpa using miss))
    exact fun h => Classical.byContradiction fun miss =>
      out (edge_hit interval bounds.1 bounds.2 zero hu (by simpa using h) miss)
  have first : X ⊆ (Msh.intervals i).run side \ Msh.blockRun i (1 + g) := by
    rintro _ ⟨z,hz,u,hu,rfl⟩
    refine ⟨(Msh.across_sub hy nm nw _ _ hz).1 ⟨by linarith [hu.1],by linarith [hu.2]⟩,?_⟩
    exact fun h => hz.1.1.2 ((same _ (fun h => hz.2 (.inl (.inr h))) hu).mp h)
  refine ⟨first,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  have off := (first hq).2
  refine ⟨?_,fun h => off ((Msh.across_end pair _ _).mp h)⟩
  obtain ⟨z,hz,u,hu,rfl⟩ := hq
  exact (same 1 (fun h => hz.2 (.inl (.inl (.inr h)))) hu).mpr hz.1.2

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
