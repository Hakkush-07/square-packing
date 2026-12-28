module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Survivors
public import SquarePacking.WastedSpace.SharpWaste.Gap.ArrivalWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Which windows are missed by transport to the next observation? -/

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

open scoped Interval

variable {pad w radius err W β : ℝ} {k' : ℕ}

/-- The part of a section whose image is still on the board. -/
def crossingDomain (i j : ℕ) :=
  Icc (0 : ℝ) L ∩ carryX (f true).flow (f false).flow (Msh.labelsAt i)
    (Msh.labelsAt j) ⁻¹' Icc 0 L

theorem crossingDomain_measurable (pair : TransversePair (f true).flow (f false).flow)
    (i j : ℕ) : MeasurableSet (Msh.crossingDomain i j) :=
  measurableSet_Icc.inter (((pair.x_continuous _).comp
    (pair.crossing_continuous _)).measurable measurableSet_Icc)

/-- Follow an eligible start backwards. If its original window meets the
final high interval, then the original start is in an endpoint zone, even
when the image of the window is much longer than the fixed window. -/
theorem arrival_cover (ready : Ready P δ x p a S η τ radius err W pad d k')
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (eq : |β| = p)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β) (hy : y ∈ Icc 0 L)
    (nw : 0 ≤ w) (i j : ℕ) :
    let F := (f true).flow
    let G := (f false).flow
    let c := Msh.labelsAt
    let T := carryX F G (c i) (c j)
    let e := edge G (velocity a x) pad (c i) (c j)
    let J := (Msh.intervals j).pull F G (c i) (c j) side
    Msh.trimmed pad w j i \ (T '' Msh.endOff pad w i j) ⊆
      T '' (Msh.crossingDomain i j ∩ (outerStrips L y w e ∪ edgeZone J w)) := by
  rintro F G c T e J q ⟨hq,miss⟩
  have pair : TransversePair F G := matched_transverse f hl
    ((shape.1.trans_le shape.2.1).trans_le shape.single.1) hs false
  let z := carryX F G (c j) (c i) q
  have inv : T z = q := pair.carry_undo _ _ _
  have path := Msh.trimmed_path hy hl hs shape ready.size.speed ready.small
    (by rw [eq]; exact ready.tilt) (zero_le_one.trans ready.size.tall) hq
    (left_mem_Icc.mpr nw) _ right_mem_uIcc
  rw [add_zero,pair.along] at path
  have inside : z ∈ insideSpan L y side := path.2
  have pos : z ∈ Icc 0 L := by
    cases side
    · change z ∈ Ioo 0 y at inside
      exact ⟨inside.1.le,inside.2.le.trans hy.2⟩
    change z ∈ Ioo y L at inside
    exact ⟨hy.1.trans inside.1.le,inside.2.le⟩
  have last := Msh.off_window hq.1.1 (left_mem_Icc.mpr (le_add_of_nonneg_right nw))
  refine ⟨z,⟨⟨pos,show T z ∈ Icc 0 L from inv.symm ▸ last.1⟩,?_⟩,inv⟩
  apply or_iff_not_imp_left.mpr
  intro outside
  have pn := zero_le_one.trans ready.size.tall
  have nonneg (q) : 0 ≤ e q := by
    have := ready.size.speed
    unfold e CoverGrid.edge height
    positivity
  obtain ⟨outer,mid⟩ := away_from_strips pos outside
  have label : crossingLabel G F (c i) z ∈ Msh.labels := by
    unfold z carryX
    rw [Function.comp_apply,pair.leaf_label]
    exact hq.1.1.1.1.2.2
  have zx : z + w ∈ Icc 0 L :=
    ⟨by linarith [pos.1],by linarith [outer.2,nonneg L]⟩
  have region : z ∈ spanInterval L y side ∧ z + w ∈ spanInterval L y side := by
    cases side
    · change z ∈ Ioo 0 y at inside
      rw [spanInterval,uIcc_of_ge (remote_order hy).1]
      have low := mid.resolve_right (by linarith [inside.2,nonneg y])
      simp only [remote,Bool.false_eq_true,↓reduceIte]
      exact ⟨⟨by linarith [pos.1],inside.2.le⟩,by linarith [zx.1],by linarith [nonneg y]⟩
    change z ∈ Ioo y L at inside
    rw [spanInterval,uIcc_of_le (remote_order hy).2]
    simp only [remote,↓reduceIte]
    exact ⟨⟨inside.1.le,by linarith [pos.2]⟩,by linarith [inside.1],by linarith [zx.2]⟩
  have padded : z ∈ Msh.paddedStarts pad w i j :=
    ⟨⟨⟨⟨pos,(Msh.retained i).2.1 _ pos,label⟩,region.1,region.2,zx⟩,outer⟩,mid⟩
  have touch : z ∈ reaches w J :=
    Classical.byContradiction fun h => miss ⟨z,⟨padded,h⟩,inv⟩
  obtain ⟨u,hit,left,right⟩ := touch
  have clear : z ∉ J := by
    change T z ∉ (Msh.intervals j).run side
    rw [inv]
    cases side
    · exact fun h => last.2 (.inl h)
    exact fun h => last.2 (.inr h)
  have limits := (Msh.intervals j).pull_bounds pair hy (c i) (c j) side
  exact edge_hit ((Msh.intervals j).pull_interval pair _ _ _) limits.1 limits.2
    (show u - z ∈ Icc (0 : ℝ) w from ⟨by linarith,by linarith⟩) (left_mem_Icc.mpr nw)
    (by rwa [add_sub_cancel] : z + (u - z) ∈ J) (by simpa using clear)

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
