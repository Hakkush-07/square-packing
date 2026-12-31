module

public import SquarePacking.SquareCovering.Sharp.ShortProfile
public import SquarePacking.WastedSpace.SharpWaste.Spans.FieldValues
public import SquarePacking.WastedSpace.SharpWaste.Spans.PaidDrops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The covering comparison field on moving short windows -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s r U e N T α K C : ℝ}
    {F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s}
    {Y : Batch e N} {S I : Finset Life} {σ : ↥I → ℝ} {P : ↥I → WindowProfile}

/-- The return argument needs no tile disjointness. Supply the velocity and
section reading of the cover in place of the defaults for a packing. -/
def ribbons {d : TransportDirection} (F : TransverseFlow (d.sectionVelocity
    (speed t L δ)) s) (σ : ↥I → ℝ) (P : ↥I → WindowProfile) (K : ℝ) (i : ↥I) :
    Tube t δ (speed t L δ) (component t L δ) where
  d := d
  anchor := s
  F := F
  a := i.val.piece.left
  b := i.val.piece.right
  l := i.val.piece.born
  r := i.val.stop
  w := (P i).w
  D := (P i).D
  M := (P i).M
  L := L
  slope := σ i
  floor := (P i).floor
  transform := compareAt K (σ i) ((P i).floor / (P i).M)

def tasks (P : ↥I → WindowProfile) (i : ↥I) := (P i).work

def shortField (F : TransverseFlow (TransportDirection.vertical.sectionVelocity
    (speed t L δ)) s) (σ : ↥I → ℝ) (P : ↥I → WindowProfile) (K : ℝ) :=
  field Finset.univ (ribbons F σ P K) (tasks P)

def InteriorWork (P : ↥I → WindowProfile) :=
  ∀ i : ↥I, Icc (P i).work.first (P i).work.last ⊆ Ioo i.val.piece.born i.val.stop

theorem ribbon_value (i : ↥I) :
    (ribbons F σ P K i).value (tasks P i) = shortValue F σ P K i := rfl

theorem Selected.pieces (sel : Selected F S I σ U α e T)
    (schedule : CoverSchedule F r U Y S) (fit : OnLife F P) (live : InteriorWork P)
    (hp : 0 < δ) (nk : 0 ≤ K)
    (cv : ContDiff ℝ 1 (TransportDirection.vertical.sectionVelocity (speed t L δ))) :
    Pieces Finset.univ (ribbons F σ P K) (tasks P) .vertical K := by
  refine ⟨?_, ?_, fun _ _ => rfl, ?_⟩
  · exact fun i _ => (schedule.data.active _ (sel.mem i)).1
  · rintro i j _ ⟨y, v⟩ hi hj
    obtain ⟨x, rfl⟩ := (F.sectionEquiv v).surjective y
    have label (k : ↥I) (h : (F.sectionEquiv v x, v) ∈ (ribbons F σ P K k).region) :
        x ∈ Ioo k.val.piece.left k.val.piece.right :=
      ⟨(F.sectionEquiv v).lt_iff_lt.mp h.2.2.1, (F.sectionEquiv v).lt_iff_lt.mp h.2.2.2⟩
    exact Subtype.ext (schedule.data.separate _ (sel.mem i) _ (sel.mem j) x v
      ⟨label _ hi, hi.1, hi.2.1⟩ ⟨label _ hj, hj.1, hj.2.1⟩)
  intro i _
  refine ⟨(fit i).order, cv.continuous, ?_, ?_, live i⟩
  · rw [ribbon_value]
    have c := (fit i).continuous hp (σ i)
    exact continuous_const.min ((continuous_const.sub
      ((c.sub continuous_const).max continuous_const)).max continuous_const)
  intro v
  unfold trace
  by_cases h : v ∈ Icc (tasks P i).first (tasks P i).last
  · rw [indicator_of_mem h, ribbon_value]
    exact comparison_cap nk ..
  rw [indicator_of_notMem h]
  exact ⟨le_rfl, nk⟩

end SquarePacking.SquareCovering.Sharp
