module

public import SquarePacking.WastedSpace.SharpWaste.Charging.GapExclusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The cost of a long contact for the constant test

The signed cap is a contraction on the small-angle branch.
The jump over a transverse interval of length at most one
costs twice the gap area divided by the squared retained length.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

private theorem tangent_expands {x y : ℝ} (hx : |x| ≤ Real.pi / 8)
    (hy : |y| ≤ Real.pi / 8) : |x - y| ≤ |Real.tan x - Real.tan y| := by
  have inv {t : ℝ} (h : |t| ≤ Real.pi / 8) : Real.arctan (Real.tan t) = t :=
    Real.arctan_tan (by linarith [(abs_le.mp h).1, Real.pi_pos])
      (by linarith [(abs_le.mp h).2, Real.pi_pos])
  have lip : |Real.arctan (Real.tan x) - Real.arctan (Real.tan y)| ≤
      1 * |Real.tan x - Real.tan y| := by
    apply (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => Real.differentiableAt_arctan t) _ (mem_univ _) (mem_univ _)
    intro t _
    rw [Real.deriv_arctan, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_le_one (by positivity)]
    linarith [sq_nonneg t]
  rwa [inv hx, inv hy, one_mul] at lip

theorem cap_jump {a b : UnitSquare} (ha : a.inclination ≤ Real.pi / 8)
    (hb : b.inclination ≤ Real.pi / 8) (δ : ℝ) (d : TransportDirection) :
    |signedCap δ b - signedCap δ a| ≤
      |Real.tan (d.sectionTile b).angle - Real.tan (d.sectionTile a).angle| := by
  apply le_trans _ (tangent_expands ((d.abs_sectionTile_angle b).trans_le hb)
    ((d.abs_sectionTile_angle a).trans_le ha))
  simp only [signedCap, ha, hb, ↓reduceIte]
  rw [max_comm (-δ), max_comm (-δ)]
  apply (abs_max_sub_max_le_abs ..).trans
  have lim : |min b.signedAngle δ - min a.signedAngle δ| ≤ |b.signedAngle - a.signedAngle| :=
    by
      have eq (x : ℝ) : min x δ = -max (-x) (-δ) := by
        rcases le_total x δ with h | h
        · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
        rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]
      rw [eq, eq, neg_sub_neg]
      exact (abs_max_sub_max_le_abs ..).trans_eq (by rw [neg_sub_neg])
  apply lim.trans_eq
  cases d
  · rfl
  change _ = |-b.signedAngle - -a.signedAngle|
  rw [neg_sub_neg, abs_sub_comm]

variable {ι : Type*} {K : Contact ι} {tile : ι → UnitSquare} {η c w : ℝ}

def Contact.jump (K : Contact ι) (tile : ι → UnitSquare) (δ : ℝ) :=
  |signedCap δ (tile K.upper) - signedCap δ (tile K.lower)|

theorem Contact.Valid.jump_le (D : K.Valid tile η c w)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) (δ : ℝ) :
    w ^ 2 * K.jump tile δ ≤ 2 * K.area tile c w := by
  have seg := D.segment
  have trim := seg.safe c ⟨by linarith [seg.length], by linarith [seg.length]⟩
  have ha := trim.lower
  have hb := trim.upper
  rw [low, TransportDirection.abs_sectionTile_angle] at ha
  rw [high, TransportDirection.abs_sectionTile_angle] at hb
  have le := cap_jump (a := tile K.lower) (b := tile K.upper)
    (by linarith [trim.small, Real.two_le_pi]) (by linarith [trim.small, Real.two_le_pi])
    δ K.normal
  have h := (mul_le_mul_of_nonneg_left le seg.length.le).trans (seg.slope (D.disjoint hd))
  unfold jump area
  linarith only [mul_le_mul_of_nonneg_left h seg.length.le]

end SquarePacking.WastedSpace.SharpWaste.Charging
