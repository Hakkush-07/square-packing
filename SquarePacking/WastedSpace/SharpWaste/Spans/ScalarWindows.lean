module

public import SquarePacking.WastedSpace.SharpWaste.Spans.ErrorSum
public import SquarePacking.WastedSpace.SharpWaste.Spans.RealBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Long windows stay on the real branch

The swept budget controls both the smoothed tilt and holes in a
neighborhood of the kernel. The estimate only needs a fixed upper
bound on their sum in units of the cap.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

variable {ι : Type} {tile : ι → UnitSquare} {δ ρ η κ B H C : ℝ}
    {Q : Tube tile δ} {R : Work}

theorem real_windows :
    ∃ A > (0 : ℝ), ∀ {ι : Type} {tile : ι → UnitSquare},
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 →
      ∀ {Q : Tube tile δ} {K D : ℝ}, Q.Basic → 0 < K →
        Q.tilt K ≤ D * Q.budget → (D + A) * Q.budget < δ →
      ∀ t ∈ Icc Q.l Q.r, ∀ y ∈ closedStrip Q t,
        magnitude tile δ Q.d (y,t) = |sectionAngle tile δ Q.d (y,t)| := by
  obtain ⟨J,pj,tilt⟩ := window_tilt
  obtain ⟨C,pc,scalar⟩ := scalar_band
  refine ⟨J + C,by positivity,?_⟩
  intro ι tile hd δ hp hs Q K D basic pk small low t ht y hy
  have wide (u) (hu : u ∈ Icc Q.l Q.r) :
      Q.F.position u Q.a + 3 ≤ Q.F.position u Q.b := by
    have le := basic.room u hu
    unfold Tube.width at le
    linarith [basic.wide]
  have height : ‖capField tile δ (Q.d.physical (y,t))‖ ≤ Q.tilt J :=
    (tilt tile hd hp hs Q.d Q.F basic.order basic.time basic.anchor wide (y,t) ⟨ht,hy⟩).1
  have holes : wasteAt tile (Q.d.physical (y,t)) ≤ Q.budget :=
    waste_in_window Q.F (section_speed hd hp hs Q.d) hd Q.d basic.order basic.time wide
      (z := (y,t)) ⟨ht,hy⟩
  rw [sectionAngle,abs_mul,show |-Q.d.sign| = 1 by
    cases Q.d <;> norm_num [TransportDirection.sign],one_mul]
  apply scalar tile hd hp hs
  unfold Tube.tilt at small height
  linarith only [height,small,low,mul_le_mul_of_nonneg_left holes pc.le,
    mul_nonneg pk.le basic.budget_nn]

theorem mean_error (basic : Q.Basic)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (grad : ∀ p,
      ‖fderiv ℝ (sectionAngle tile δ Q.d) p‖ ≤ gradDensity tile Q.d C p)
    {t y : ℝ} (ht : t ∈ Icc Q.l Q.r) (hy : y ∈ closedStrip Q t) :
    |Q.mean t - sectionAngle tile δ Q.d (y,t)| ≤ 2 * rowCost Q C t := by
  let f := sectionAngle tile δ Q.d
  have cf := sectionAngle_smooth hd hp Q.d
  let a := Q.F.position t Q.a
  have one (x) (hx : x ∈ closedStrip Q t) :
      |f (x,t) - f (a,t)| ≤ rowCost Q C t := by
    refine (section_variation cf t hx).trans ?_
    have ct : Continuous (fun y => |transverseDerivative f (y,t)|) :=
      ((continuous_transverseDerivative cf).comp (continuous_id'.prodMk continuous_const)).abs
    have ci : Continuous (fun y => gradDensity tile Q.d C (y,t)) :=
      (continuous_density ..).comp (continuous_id'.prodMk continuous_const)
    apply integral_mono ct.integrableOn_Icc ci.integrableOn_Icc
    intro z
    have h := (fderiv ℝ f (z,t)).le_opNorm (1,0)
    rw [show ‖((1,0) : Point)‖ = 1 by simp,mul_one,Real.norm_eq_abs] at h
    exact h.trans (grad _)
  have avg : |Q.mean t - f (a,t)| ≤ rowCost Q C t := by
    apply basic.weight.toSectionWeight.error
      (cf.continuous.comp ((continuous_const.add continuous_id').prodMk continuous_const))
    intro x hx
    have room := basic.room t ht
    unfold Tube.width at room
    exact one (Q.F.position t Q.a + x) ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have h := one y hy
  rw [abs_sub_comm] at h
  exact (abs_sub_le _ (f (a,t)) _).trans ((add_le_add avg h).trans_eq (by ring))

def profileError (Q : Tube tile δ) (R : Work) (C t : ℝ) :=
  2 * rowCost Q C t + patchError Q R t

theorem profile_error (basic : Q.Basic)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (grad : ∀ p,
      ‖fderiv ℝ (sectionAngle tile δ Q.d) p‖ ≤ gradDensity tile Q.d C p)
    (zero : Q.slope = 0) {t y : ℝ} (ht : t ∈ Icc Q.l Q.r) (hy : y ∈ closedStrip Q t)
    (scalar : magnitude tile δ Q.d (y, t) = |sectionAngle tile δ Q.d (y, t)|) (R : Work) :
    |magnitude tile δ Q.d (y,t) - uncut Q R t| ≤ profileError Q R C t := by
  rw [scalar,profileError,patchError]
  apply (abs_sub_le _ (Q.discrepancy t) _).trans
  rw [abs_sub_comm (uncut Q R t),Tube.discrepancy,zero,sub_zero]
  exact add_le_add ((abs_abs_sub_abs_le_abs_sub ..).trans
    ((abs_sub_comm ..).trans_le (mean_error basic hd hp grad ht hy))) le_rfl

end SquarePacking.WastedSpace.SharpWaste.Spans
