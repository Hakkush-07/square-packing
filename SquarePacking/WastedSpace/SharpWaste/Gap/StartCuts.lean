module

public import SquarePacking.WastedSpace.SharpWaste.Gap.GridCrossing
public import SquarePacking.WastedSpace.SharpWaste.Gap.GridBalance
public import SquarePacking.WastedSpace.SharpWaste.Gap.MeshDelay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Keeping starting windows on the correct side of every cut -/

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

/-- Each cut is tested on both sides since a newly high coordinate
is initially known to be on the board only at the terminal observation. -/
def windowCut (E : ℝ → ℝ) (w q : ℝ) := Icc (q - (E q + w)) (q + (E q + w))

theorem windowCut_volume (E : ℝ → ℝ) (w q : ℝ) :
    volume (windowCut E w q) = ENNReal.ofReal (2 * (E q + w)) := by
  rw [windowCut,Real.volume_Icc]
  congr 1
  ring

open scoped Interval in
theorem away_cut {v u : Point → ℝ} {s r : ℝ}
    {F : TransverseFlow v s} {G : TransverseFlow u r} (pair : TransversePair F G)
    {A pad w a b z q : ℝ} (na : 0 ≤ A) (small : A ≤ 1 / 4)
    (slow : ∀ z, |v z| ≤ A) (np : 0 ≤ pad) (nw : 0 ≤ w)
    (out : z ∉ windowCut (edge G A pad a b) w q) :
    (carryX F G a b z ≤ q → z < q - edge G A pad a b q - w) ∧
    (q ≤ carryX F G a b z → q + edge G A pad a b q < z) := by
  let h := edge G A pad a b q
  have nh : 0 ≤ h := by unfold h CoverGrid.edge height; positivity
  have far : h + w < |z - q| := by
    apply lt_of_not_ge
    intro near
    have bd := abs_le.mp near
    exact out (show z ∈ Icc (q - (h + w)) (q + (h + w)) from ⟨by linarith,by linarith⟩)
  let t := crossingLabel G F a z
  have dist : edge G A pad a b q < |leafX F G a t - q| := by
    rw [show leafX F G a t = z from pair.leaf_inverse _ _]
    exact lt_of_le_of_lt (le_add_of_nonneg_right nw) far
  have travel := CoverGrid.no_crossing pair na small slow np dist _ right_mem_uIcc
  rw [pair.along,show leafX F G a t = z from pair.leaf_inverse _ _] at travel
  change |carryX F G a b z - z| < |z - q| at travel
  change (carryX F G a b z ≤ q → z < q - h - w) ∧
    (q ≤ carryX F G a b z → q + h < z)
  rcases le_total z q with le|le
  · rw [abs_of_nonpos (sub_nonpos.mpr le)] at travel far
    have d := (abs_lt.mp travel).2
    exact ⟨fun _ => by linarith,fun _ => by linarith⟩
  rw [abs_of_nonneg (sub_nonneg.mpr le)] at travel far
  have d := (abs_lt.mp travel).1
  exact ⟨fun _ => by linarith,fun _ => by linarith⟩

/-- A point in the final pullback, away from the three cuts, gives
a trimmed start once its label and initial window have been checked. -/
theorem eligible_start (pair : TransversePair (f true).flow (f false).flow)
    (hy : y ∈ Icc 0 L) (na : 0 ≤ velocity a x) (small : velocity a x ≤ 1 / 4)
    (slow : ∀ z, |TransportDirection.vertical.sectionVelocity
      (capVelocity P.pinwheelCompletion δ) z| ≤ velocity a x)
    {i : ℕ} {w pad z : ℝ} (np : 0 ≤ pad) (nw : 0 ≤ w)
    (hit : z ∈ Msh.blockRun i g)
    (off : ∀ u ∈ Icc z (z + w), u ∉ (Msh.intervals i).run side)
    (label : crossingLabel (f false).flow (f true).flow (Msh.labelsAt i) z ∈ Msh.labels)
    (away :
      let e := edge (f false).flow (velocity a x) pad (Msh.labelsAt i) (Msh.labelsAt (i + g))
      z ∉ (windowCut e w 0 ∪ windowCut e w L) ∪ windowCut e w y) :
    z ∈ Msh.trimmed pad w i (i + g) := by
  let c := Msh.labelsAt
  let E := edge (f false).flow (velocity a x) pad (c i) (c (i + g))
  let u := carryX (f true).flow (f false).flow (c i) (c (i + g)) z
  change u ∈ (Msh.intervals (i + g)).run side at hit
  have endpt : u ∈ Icc 0 L := by
    cases side
    · exact ⟨((Msh.intervals _).below hit).1,((Msh.intervals _).below hit).2.trans hy.2⟩
    exact ⟨hy.1.trans ((Msh.intervals _).above hit).1,((Msh.intervals _).above hit).2⟩
  have ne (q) : 0 ≤ E q := by unfold E CoverGrid.edge height; positivity
  have safe (q) (out : z ∉ windowCut E w q) :
      (u ≤ q → z < q - E q - w) ∧ (q ≤ u → q + E q < z) :=
    away_cut pair na small slow np nw out
  obtain ⟨lr,mid⟩ := not_or.mp away
  obtain ⟨left,right⟩ := not_or.mp lr
  have lo : E 0 < z := by linarith only [(safe 0 left).2 endpt.1]
  have hi := (safe L right).1 endpt.2
  have start : z ∈ Icc 0 L := ⟨by linarith [ne 0],by linarith [ne L]⟩
  have stop : z + w ∈ Icc 0 L := ⟨by linarith [ne 0],by linarith [ne L]⟩
  have inside := (Msh.retained i).2.1 z start
  refine ⟨⟨⟨⟨⟨start,inside,label⟩,?_⟩,?_⟩,lo,hi⟩,?_⟩
  · cases side
    · have h := (safe y mid).1 ((Msh.intervals _).below hit).2
      rw [spanInterval,uIcc_of_ge (remote_order hy).1]
      change z ∈ Icc (-5) y ∧ z + w ∈ Icc (-5) y ∩ Icc 0 L
      exact ⟨⟨by linarith [start.1],by linarith [ne y]⟩,
        ⟨by linarith [stop.1],by linarith [ne y]⟩,stop⟩
    have h := (safe y mid).2 ((Msh.intervals _).above hit).1
    rw [spanInterval,uIcc_of_le (remote_order hy).2]
    change z ∈ Icc y (L + 5) ∧ z + w ∈ Icc y (L + 5) ∩ Icc 0 L
    exact ⟨⟨by linarith [ne y],by linarith [start.2]⟩,
      ⟨by linarith [ne y],by linarith [stop.2]⟩,stop⟩
  · rintro (⟨t,mem,beg,fin⟩|⟨t,mem,beg,fin⟩)
    · cases side
      · exact off t ⟨beg,fin⟩ mem
      have h := (safe y mid).2 ((Msh.intervals _).above hit).1
      linarith [((Msh.intervals _).below mem).2,ne y]
    cases side
    · have h := (safe y mid).1 ((Msh.intervals _).below hit).2
      linarith [((Msh.intervals _).above mem).1,ne y]
    exact off t ⟨beg,fin⟩ mem
  rcases le_total u y with le|le
  · exact Or.inl ((safe y mid).1 le)
  exact Or.inr ((safe y mid).2 le)

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
