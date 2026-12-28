module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Portions
public import SquarePacking.WastedSpace.SharpWaste.Gap.Local
import Mathlib.Tactic.Linarith

/-! # Where a removed split slab is charged
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Spans Real

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
    {Q : Tube tile δ} {R : Work} {ν : Measure ℝ} {A : Set Point} {Y : Set ℝ}

/-- Each retained slab contributes exactly the variation on its own
time interval. Use only the slab centers whose payments are omitted. -/
theorem slab_portion (sep : Spaced R.centers)
    (law : TimeMeasure (Q.value R) R.first R.last ν)
    (S : Finset ℝ) (keep : S ⊆ R.kept)
    (sub : ∀ t ∈ S, slab t ⊆ Y) (my : MeasurableSet Y) :
    (∑ t ∈ S, Q.slabValue t) ≤ ENNReal.ofReal Q.M * Q.withEnds R ν Y := by
  have member (t) (ht : t ∈ S) := (included_mem (keep ht)).1
  have apart : (↑S : Set ℝ).PairwiseDisjoint (fun t => Ioc (t - 1/8) (t + 1/8)) := by
    intro t ht u hu ne
    apply Set.disjoint_left.mpr
    intro z hz hz'
    rcases le_abs.mp (sep _ (member t ht) _ (member u hu) ne) with h|h <;>
      linarith only [h,hz.1,hz.2,hz'.1,hz'.2]
  apply le_trans _ (portion_intervals S (fun t => t - 1/8) (fun t => t + 1/8) law ?_
    apart (fun t ht => Ioc_subset_Icc_self.trans (sub t ht)) my)
  · exact le_of_eq (Finset.sum_congr rfl fun t ht =>
      (patched_cost sep Q.discrepancy Q.transform Q.M Q.floor (member t ht)).symm)
  intro t ht
  obtain ⟨_,a,b⟩ := Finset.mem_filter.mp (keep ht)
  exact ⟨a,by linarith,b⟩

/-- A section at a nearby time stays within one width and the travel
time of any given point of the original strip. -/
theorem section_distance {z x t u D h : ℝ}
    (speed : ∀ p, ‖Q.d.sectionVelocity (capVelocity tile δ) p‖ ≤ 1)
    (width : Q.width t ≤ D) (here : z ∈ strip Q t) (there : x ∈ strip Q u)
    (close : |t - u| ≤ h) :
    dist (Q.d.physical (z,t)) (Q.d.physical (x,u)) ≤ D + h := by
  have move (c) : |Q.F.position t c - Q.F.position u c| ≤ h := by
    have b := (Q.F.lipschitz_trajectory (L := 1) (by simpa using speed) c).dist_le_mul t u
    rw [NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq] at b
    exact b.trans close
  rw [Q.d.physical.isometry.dist_eq,Prod.dist_eq]
  simp only [Real.dist_eq]
  unfold Tube.width at width
  apply max_le
  · apply abs_le.mpr
    constructor <;> linarith only [width,here.1,here.2,there.1,there.2,
      (abs_le.mp (move Q.a)).2,(abs_le.mp (move Q.b)).1]
  exact close.trans (le_add_of_nonneg_left (by linarith only [width,here.1,here.2]))

/-- If the assigned gap meets A, its entire slab lies in the enlargement.
Use the row of the actual contact to recover its time in the window. -/
theorem paid_slab_inside {α : Type*} {W : Windows α} {i : α}
    {k : Contact ι} {s t D η c w z : ℝ} {p : Point}
    (use : SlabUse W tile k i s) (normal : k.normal = Q.d)
    (reg : W.region Q.d i = Q.region)
    (valid : k.Valid tile η c w) (paid : p ∈ k.gap tile c w) (hp : p ∈ A)
    (speed : ∀ y, ‖Q.d.sectionVelocity (capVelocity tile δ) y‖ ≤ 1)
    (width : Q.width t ≤ D) (time : t ∈ slab s) (hz : z ∈ strip Q t) :
    Q.d.physical (z,t) ∈ Metric.cthickening (D + 1 / 4) A := by
  have face := Contact.near_of_gap valid paid (p := p) (by simp)
  have live := use.inside _ face
  have row := face.2
  rw [normal,reg] at live
  rw [normal] at row
  let y := Q.d.physical.symm p
  have hy : y.1 ∈ strip Q y.2 := live.2.2
  have close : |t - y.2| ≤ 1 / 4 := by
    unfold y
    apply abs_le.mpr
    constructor <;> linarith only [time.1,time.2,abs_le.mp row,abs_le.mp use.row]
  apply Metric.mem_cthickening_of_dist_le _ _ _ _ hp
  have dist' := section_distance speed width hz hy close
  rw [Prod.mk.eta,show Q.d.physical y = p from Q.d.physical.apply_symm_apply p] at dist'
  exact dist'

end SquarePacking.WastedSpace.SharpWaste.Gap
