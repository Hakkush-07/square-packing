module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FrameLines
import Mathlib.Tactic.Linarith

/-! # Choosing lines with several simultaneous area bounds -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

/-- An exceptional set of line positions with an absolute length bound. -/
def OffLines (d : ℝ) (P : ℝ → Prop) :=
  ∃ X : Set ℝ, MeasurableSet X ∧ volume X ≤ ENNReal.ofReal d ∧ ∀ x ∉ X, P x

namespace OffLines

variable {P Q : ℝ → Prop} {d e a b t : ℝ}

theorem both (f : OffLines d P) (g : OffLines e Q) (pd : 0 ≤ d) (pe : 0 ≤ e) :
    OffLines (d + e) (fun x => P x ∧ Q x) := by
  obtain ⟨X,mx,cx,fx⟩ := f
  obtain ⟨Y,my,cy,gy⟩ := g
  refine ⟨X ∪ Y,mx.union my,?_,fun x h =>
    ⟨fx x (fun a => h (.inl a)),gy x (fun a => h (.inr a))⟩⟩
  rw [ENNReal.ofReal_add pd pe]
  exact (measure_union_le X Y).trans (add_le_add cx cy)

theorem shift (f : OffLines d P) (h : ℝ) : OffLines d (fun x => P (x + h)) := by
  obtain ⟨X,m,c,g⟩ := f
  refine ⟨(· + h) ⁻¹' X,m.preimage (measurable_id'.add measurable_const),?_,
    fun x hx => g (x + h) hx⟩
  rwa [measure_preimage_add_right]

theorem pick (f : OffLines d P) (nd : 0 ≤ d) (room : d < b - a) :
    ∃ x ∈ Icc a b, P x := by
  obtain ⟨X,_,c,g⟩ := f
  by_contra! h
  have sub : Icc a b ⊆ X := fun x hx => by_contra fun out => h x hx (g x out)
  have le := (measure_mono sub).trans c
  rw [Real.volume_Icc,ENNReal.ofReal_le_ofReal_iff nd] at le
  exact room.not_ge le

private theorem tail {f : ℝ → ℝ≥0∞} (m : Measurable f) (pt : 0 < t)
    (cost : (∫⁻ x, f x) ≤ ENNReal.ofReal t * ENNReal.ofReal d) :
    OffLines d (fun x => f x ≤ ENNReal.ofReal t) := by
  let X := {x | ENNReal.ofReal t ≤ f x}
  have mx : MeasurableSet X := measurableSet_le measurable_const m
  refine ⟨X,mx,?_,fun _ h => le_of_not_ge h⟩
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr pt).ne' ENNReal.ofReal_ne_top).mp
  rw [← setLIntegral_const]
  exact (setLIntegral_mono' (g := f) mx (fun _ h => h)).trans
    ((setLIntegral_le_lintegral X f).trans cost)

theorem rows {S : Set Point} (ms : MeasurableSet S) (pt : 0 < t)
    (cost : volume S ≤ ENNReal.ofReal t * ENNReal.ofReal d) :
    OffLines d (fun y => volume ((fun x => (x, y)) ⁻¹' S) ≤ ENNReal.ofReal t) := by
  rw [Measure.volume_eq_prod,Measure.prod_apply_symm ms] at cost
  exact tail (measurable_measure_prodMk_right ms) pt cost

theorem columns {S : Set Point} (ms : MeasurableSet S) (pt : 0 < t)
    (cost : volume S ≤ ENNReal.ofReal t * ENNReal.ofReal d) :
    OffLines d (fun x => volume (Prod.mk x ⁻¹' S) ≤ ENNReal.ofReal t) := by
  rw [Measure.volume_eq_prod,Measure.prod_apply ms] at cost
  exact tail (measurable_measure_prodMk_left ms) pt cost

theorem outside {X : Set ℝ} (mx : MeasurableSet X) (c : volume X ≤ ENNReal.ofReal d) :
    OffLines d (fun x => x ∉ X) := ⟨X,mx,c,fun _ h => h⟩

end OffLines

variable {ι : Type*} {q : ι → UnitSquare} {a b l u : ℝ}

theorem padded_measurable (q : ι → UnitSquare) (a b l u : ℝ) :
    MeasurableSet (paddedHoles q a b l u) :=
  (measurableSet_Icc.prod measurableSet_Icc).diff
    (isOpen_iUnion fun i => (q i).isOpen_openTile).measurableSet

theorem frame_inside : frameHoles q (Icc a b ×ˢ Icc l u) ⊆ paddedHoles q a b l u := by
  refine sdiff_subset_sdiff_left (prod_mono (Icc_subset_Icc ?_ ?_) (Icc_subset_Icc ?_ ?_)) <;>
    linarith

theorem row_inside {y : ℝ} (hy : y ∈ Icc l u) :
    edgeHoles q (fun x => (x, y)) a b ⊆ (fun x => (x, y)) ⁻¹' paddedHoles q a b l u := by
  intro x hx
  apply frame_inside
  exact ⟨⟨hx.1,hy⟩,fun h => hx.2 (by simpa only [preimage_iUnion] using
    (show x ∈ (fun x => (x, y)) ⁻¹' ⋃ i, (q i).openTile from h))⟩

theorem column_inside {x : ℝ} (hx : x ∈ Icc a b) :
    edgeHoles q (Prod.mk x) l u ⊆ Prod.mk x ⁻¹' paddedHoles q a b l u := by
  intro y hy
  apply frame_inside
  exact ⟨⟨hx,hy.1⟩,fun h => hy.2 (by simpa only [preimage_iUnion] using
    (show y ∈ Prod.mk x ⁻¹' ⋃ i, (q i).openTile from h))⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
