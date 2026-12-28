module

public import SquarePacking.WastedSpace.SharpWaste.Gap.StripProjection
public import SquarePacking.WastedSpace.SharpWaste.Gap.BandLabels
import Mathlib.Tactic.Linarith

/-! # One label cover for the contact test and the high variation test -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

/-- A physical buffer adds at most twice its radius to the transverse
margin, even when a path meets the buffer beyond the end of the span. -/
theorem buffered_strips {v : Point → ℝ} {s : ℝ} (F : TransverseFlow v s)
    (hv : ContDiff ℝ 1 v) (speed : ∀ z, |v z| ≤ 1)
    {x B R : ℝ} (nr : 0 ≤ R) {j : Bool} {Y : Set Point}
    (bd : ∀ y ∈ Y, ‖y‖ ≤ R) {ι : Type} {I : Finset ι} {a b : ι → ℝ}
    (sub : Y ⊆ strips F I a b B) :
    ∃ W : Set ℝ, MeasurableSet W ∧
      volume W ≤ stripCost (v := v) I a b (B + 2 * (3 * x ^ 2 + 7)) ∧
      ∀ t y, (axis j).physical (F.position t y, t) ∈ testMargin x j Y → y ∈ W := by
  let C := 3 * x ^ 2 + 7
  have nc : 0 ≤ C := by unfold C; positivity
  obtain ⟨W,mw,c,cover⟩ := project_strips F hv
    (by linarith : -R - C ≤ R + C) I a b (B + 2 * C)
  refine ⟨W,mw,c,?_⟩
  intro t y hit
  obtain ⟨z,hz,near⟩ := near_test hit
  rw [(axis j).physical.isometry.dist_eq,Prod.dist_eq,max_le_iff,
    Real.dist_eq,Real.dist_eq] at near
  have ht := bd z hz
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs] at ht
  have time : |t - z.2| ≤ C := near.2
  have pos : |F.position t y - z.1| ≤ C := near.1
  have move (a : ℝ) : |F.position t a - F.position z.2 a| ≤ C := by
    have m := (F.lipschitz_trajectory (L := 1) (fun p => by
      simpa [Real.norm_eq_abs] using speed p) a).dist_le_mul t z.2
    simp only [NNReal.coe_one,one_mul,Real.dist_eq] at m
    exact m.trans time
  apply cover t (by constructor <;> linarith [abs_le.mp ht.2,abs_le.mp time]) y
  obtain ⟨i,hi,left,right⟩ := sub hz
  refine ⟨i,hi,?_,?_⟩ <;> dsimp only <;>
    linarith [abs_le.mp pos,abs_le.mp (move (a i)),abs_le.mp (move (b i))]

end SquarePacking.WastedSpace.SharpWaste.Gap
