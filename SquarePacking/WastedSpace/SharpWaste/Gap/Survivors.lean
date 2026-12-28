module

public import SquarePacking.WastedSpace.SharpWaste.Gap.GridSpan
public import SquarePacking.WastedSpace.SharpWaste.Gap.HistoryTurns
import Mathlib.Tactic.Linarith

/-! # Windows kept through a change of observed high interval -/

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

open scoped Interval

/-- All physical points used by the averaging windows with left ends in A. -/
def windowPoints (w : ℝ) (A : Set ℝ) := {z | ∃ x ∈ A, ∃ t ∈ Icc 0 w, x + t = z}

theorem windowPoints_measurable {A : Set ℝ} (ma : MeasurableSet A) {w : ℝ} (nw : 0 ≤ w) :
    MeasurableSet (windowPoints w A) := by
  have eq : windowPoints w A = A ∪ ((fun z => z - w) ⁻¹' A) ∪ ⋃ x ∈ A, Ioo x (x + w) := by
    ext z
    constructor
    · rintro ⟨x,hx,t,⟨lo,hi⟩,rfl⟩
      rcases lo.eq_or_lt with e | pos
      · exact .inl (.inl (by simpa [← e]))
      rcases hi.eq_or_lt with e | small
      · exact .inl (.inr (by simpa [e]))
      exact .inr (mem_iUnion₂.mpr ⟨x,hx,by linarith,by linarith⟩)
    rintro ((h|h)|h)
    · exact ⟨z,h,0,⟨le_rfl,nw⟩,add_zero _⟩
    · exact ⟨z - w,h,w,⟨nw,le_rfl⟩,sub_add_cancel _ _⟩
    obtain ⟨x,hx,lo,hi⟩ := mem_iUnion₂.mp h
    exact ⟨x,hx,z - x,⟨by linarith,by linarith⟩,by ring⟩
  rw [eq]
  exact (ma.union ((measurable_id'.sub measurable_const) ma)).union
    (isOpen_biUnion fun _ _ => isOpen_Ioo).measurableSet

namespace BandMesh

variable {pad w radius err W β : ℝ} {i j k' : ℕ}

/-- The variation estimate only needs an off test at the last observation.
At the start both off and high windows are allowed. -/
def endOff (pad w : ℝ) (i j : ℕ) :=
  Msh.paddedStarts pad w i j \ reaches w ((Msh.intervals j).pull
    (f true).flow (f false).flow (Msh.labelsAt i) (Msh.labelsAt j) side)

theorem endOff_measurable (pair : TransversePair (f true).flow (f false).flow)
    (nw : 0 ≤ w) (pad : ℝ) (i j : ℕ) : MeasurableSet (Msh.endOff pad w i j) :=
  (Msh.padded_measurable pair pad w i j).diff
    (reaches_interval ((Msh.intervals j).pull_interval pair _ _ _) nw).measurableSet

theorem endOff_width (pad w : ℝ) (i j : ℕ) :
    volume (Msh.endOff pad w i j) ≤ ENNReal.ofReal (η * x ^ 24) := by
  apply le_trans _ (Msh.fixed.2.2 (Msh.labelsAt i))
  exact measure_mono fun _ hz => hz.1.1.1.1

theorem endOff_disjoint (pad w : ℝ) (i j : ℕ) :
    Disjoint (windowPoints w (Msh.endOff pad w i j))
      ((Msh.intervals j).pull (f true).flow (f false).flow (Msh.labelsAt i)
        (Msh.labelsAt j) side) := by
  rw [disjoint_left]
  rintro _ ⟨z,hz,t,⟨lo,hi⟩,rfl⟩ hit
  exact hz.2 ⟨z + t,hit,by linarith,by linarith⟩

/-- Follow precisely the trimmed anchors whose whole initial window avoids
the final high interval pulled back by the flow. -/
def survivors (pad w : ℝ) (i j : ℕ) :=
  Msh.trimmed pad w i j \ reaches w ((Msh.intervals j).pull
    (f true).flow (f false).flow (Msh.labelsAt i) (Msh.labelsAt j) side)

theorem survivors_measurable (pair : TransversePair (f true).flow (f false).flow)
    (nw : 0 ≤ w) (pad : ℝ) (i j : ℕ) : MeasurableSet (Msh.survivors pad w i j) :=
  (Msh.trimmed_measurable pair w nw pad i j).diff
    (reaches_interval ((Msh.intervals j).pull_interval pair _ _ _) nw).measurableSet

theorem survivors_endOff {pad w : ℝ} :
    Msh.survivors pad w i j ⊆ Msh.endOff pad w i j :=
  fun _ h => ⟨Msh.trimmed_padded h.1,h.2⟩

/-- Starts of returning windows in the first section, before transport.
This includes windows which meet the initial high interval only partly. -/
def returning (pad w : ℝ) (i j : ℕ) :=
  Msh.endOff pad w i j \ Msh.survivors pad w i j

theorem returning_iff {z : ℝ} :
    z ∈ Msh.returning pad w i j ↔ z ∈ Msh.endOff pad w i j ∧
      z ∈ reaches w ((Msh.intervals i).run false) ∪ reaches w ((Msh.intervals i).run true) := by
  constructor
  · rintro ⟨h,out⟩
    exact ⟨h,Classical.byContradiction fun miss =>
      out ⟨⟨⟨⟨h.1.1.1,miss⟩,h.1.1.2⟩,h.1.2⟩,h.2⟩⟩
  exact fun h => ⟨h.1,fun mem => mem.1.1.1.2 h.2⟩

/-- An expanding front whose final interval contains the window contributes
to the paid term of grid_balance for this same choice of survivors. -/
theorem swept_paid (pad : ℝ) (nw : 0 ≤ w) {z : ℝ} (start : z ∈ Msh.anchors i w)
    (hit : z ∈ (Msh.intervals j).pull (f true).flow (f false).flow (Msh.labelsAt i)
      (Msh.labelsAt j) side) :
    z ∈ Msh.anchors i w \ Msh.survivors pad w i j :=
  ⟨start,fun mem => mem.2 ⟨z,hit,le_rfl,le_add_of_nonneg_right nw⟩⟩

theorem endOff_path (ready : Ready P δ x p a S η τ radius err W pad d k')
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (eq : |β| = p)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β) (hy : y ∈ Icc 0 L)
    (i j : ℕ) (w : ℝ) :
    let F := (f true).flow
    let G := (f false).flow
    let c := Msh.labelsAt
    ∀ z, leafX F G (c i) z ∈ windowPoints w (Msh.endOff pad w i j) →
      ∀ t ∈ uIcc (leafTime F G (c i) z) (leafTime F G (c j) z),
        F.sectionPath z t ∈ rect L L ∧ F.position t z ∈ insideSpan L y side := by
  rintro F G c z ⟨u,hu,t,ht,hz⟩
  have pair : TransversePair F G := matched_transverse f hl
    ((shape.1.trans_le shape.2.1).trans_le shape.single.1) hs false
  have path := Msh.padded_path hy hl hs shape ready.size.speed ready.small
    (by rw [eq]; exact ready.tilt) (zero_le_one.trans ready.size.tall) hu.1 ht
  dsimp only at path
  rw [hz,pair.leaf_label] at path
  exact path

/-- At the second end use the actual image, allowing for stretch. -/
theorem endOff_ends (ready : Ready P δ x p a S η τ radius err W pad d k')
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (eq : |β| = p)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β) (hy : y ∈ Icc 0 L)
    (i j : ℕ) (w : ℝ) :
    let X := windowPoints w (Msh.endOff pad w i j)
    X ⊆ Icc 0 L ∧
      carryX (f true).flow (f false).flow (Msh.labelsAt i) (Msh.labelsAt j) '' X ⊆
        Msh.offSection j := by
  intro X
  constructor
  · rintro _ ⟨z,hz,t,⟨lo,hi⟩,rfl⟩
    exact ⟨by linarith [hz.1.1.1.1.1.1],by linarith [hz.1.1.1.2.2.2.2]⟩
  rintro _ ⟨z,hz,rfl⟩
  have pair : TransversePair (f true).flow (f false).flow :=
    matched_transverse f hl ((shape.1.trans_le shape.2.1).trans_le shape.single.1)
      hs false
  let u := crossingLabel (f false).flow (f true).flow (Msh.labelsAt i) z
  have last := Msh.endOff_path ready hl hs eq shape hy i j w u
    (by unfold u; rwa [pair.leaf_inverse]) _ right_mem_uIcc
  rw [pair.along] at last
  have out := disjoint_left.mp (Msh.endOff_disjoint pad w i j) hz
  let v := carryX (f true).flow (f false).flow (Msh.labelsAt i) (Msh.labelsAt j) z
  have inside : v ∈ insideSpan L y side := last.2
  change v ∉ (Msh.intervals j).run side at out
  cases side
  · change v ∈ Ioo 0 y at inside
    exact ⟨⟨inside.1.le,inside.2.le.trans hy.2⟩,fun h => out (h.resolve_right
      (fun hit => inside.2.not_ge ((Msh.intervals j).above hit).1))⟩
  change v ∈ Ioo y L at inside
  exact ⟨⟨hy.1.trans inside.1.le,inside.2.le⟩,fun h => out (h.resolve_left
    (fun hit => inside.1.not_ge ((Msh.intervals j).below hit).2))⟩

/-- Both ends are eligible for the off-interval estimates. At the second
end the set is the actual image, allowing for stretch over the flight. -/
theorem survivor_ends (ready : Ready P δ x p a S η τ radius err W pad d k')
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (eq : |β| = p)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β) (hy : y ∈ Icc 0 L)
    (i j : ℕ) (w : ℝ) :
    let X := windowPoints w (Msh.survivors pad w i j)
    X ⊆ Msh.offSection i ∧
      carryX (f true).flow (f false).flow (Msh.labelsAt i) (Msh.labelsAt j) '' X ⊆
        Msh.offSection j := by
  intro X
  constructor
  · rintro _ ⟨z,hz,t,⟨lo,hi⟩,rfl⟩
    exact Msh.off_window hz.1.1.1 ⟨by linarith,by linarith⟩
  apply Subset.trans _ (Msh.endOff_ends ready hl hs eq shape hy i j w).2
  apply image_mono
  rintro _ ⟨z,hz,t,ht,rfl⟩
  exact ⟨z,Msh.survivors_endOff hz,t,ht,rfl⟩

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
