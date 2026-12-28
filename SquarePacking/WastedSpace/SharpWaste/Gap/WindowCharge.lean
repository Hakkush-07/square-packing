module

public import SquarePacking.WastedSpace.SharpWaste.Gap.SmoothReserve
import Mathlib.Tactic.Linarith

/-! # The retained charge on one working window
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Spans Real

variable {ι : Type} {tile : ι → UnitSquare} {δ ρ η κ τ B H D : ℝ}
    {Q : Tube tile δ} {R : Work} {ν : Measure ℝ} {A : Set Point}
    {α : Type*} {Z : Windows α} {i : α}

/-- A payment assigned to this window witnesses the deletion. -/
def touched (Z : Windows α) (i : α) (Q : Tube tile δ) (η t : ℝ) (A : Set Point) :=
  ∃ (k : Contact ι) (c w : ℝ) (p : Point), SlabUse Z tile k i t ∧ k.normal = Q.d ∧
    k.Valid tile η c w ∧ p ∈ k.gap tile c w ∧ p ∈ A

/-- The original window is charged against retained slabs and retained
smooth demand. The factor two allows the same physical variation for
both losses, independently of the number of removed contacts. -/
theorem window_charge
    (ready : Q.Ready R ρ η κ B H) (acc : Accuracy τ ρ η κ)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ π / 8) (slow : 2 * δ ≤ 1)
    (reg : Z.region Q.d i = Q.region) (cent : Z.centers Q.d i = R.centers)
    (width : ∀ t ∈ Icc R.first R.last, Q.width t ≤ D)
    (law : TimeMeasure (Q.value R) R.first R.last ν)
    (S : Finset ℝ) (sub : S ⊆ R.kept)
    (hit : ∀ t ∈ R.kept, t ∉ S → touched Z i Q η t A)
    (f : TransportDirection → Point → ℝ)
    (ig : Integrable (f Q.d)) (nn : ∀ p, 0 ≤ f Q.d p)
    (cost : ∀ {p}, Active (restrictSites Z A) tile Q.d p ρ η → ∀ v : ℝ, |v| ≤ 2 * δ →
      |fderiv ℝ (sectionAngle tile δ Q.d) p (v, 1)| ≤ f Q.d p) :
    Q.total R ≤ (∑ t ∈ S, Q.slabValue t) + ENNReal.ofReal (∫ p, Q.share f p) +
      2 * (ENNReal.ofReal Q.M * Q.withEnds R ν (covered Q R (Metric.cthickening (D + 3) A))) := by
  classical
  let Y := covered Q R (Metric.cthickening (D + 3) A)
  have my : MeasurableSet Y := (covered_closed Metric.isClosed_cthickening).measurableSet
  have cover (s : ℝ) (h : s ∈ R.kept \ S) : slab s ⊆ Y := by
    obtain ⟨mem,drop⟩ := Finset.mem_sdiff.mp h
    obtain ⟨k,c,w,p,use,normal,valid,paid,hp'⟩ := hit s mem drop
    intro t ht
    have live := (included_mem mem).2 ht
    refine ⟨live,fun z hz => ?_⟩
    apply Metric.cthickening_mono (show D + 1 / 4 ≤ D + 3 by linarith) A
    exact paid_slab_inside use normal reg valid paid hp'
      (fun z => (Q.speed hd hp hs z).trans slow) (width t live) ht hz
  have removed := slab_portion ready.slabs.separated law (R.kept \ S)
    Finset.sdiff_subset cover my
  apply (smooth_reserve ready acc hd hp hs slow reg cent width law f ig nn cost).trans
  rw [slabTotal,← Finset.sum_inter_add_sum_sdiff R.kept S,Finset.inter_eq_right.mpr sub,
    two_mul,← add_assoc,add_right_comm (∑ t ∈ S, Q.slabValue t)]
  exact add_le_add (add_le_add le_rfl removed) le_rfl

end SquarePacking.WastedSpace.SharpWaste.Gap
