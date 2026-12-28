module

public import SquarePacking.WastedSpace.BelowInteger.Cuts
import Mathlib.Tactic.Linarith

/-! # Upright rows along a bent cut

Row j starts at the cut evaluated at j + 1, with the tilted columns
skipped. The same formula works below B, where the skip is zero.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.BelowInteger.Block

open Staircase Deficiency.Coefficients.Blocks

variable {s g z χ : ℝ} {B M P i j k l r : ℕ} {X : ℝ → ℝ} {p : Point}

def upright (g : ℝ) (X : ℝ → ℝ) (r i j : ℕ) : UnitSquare :=
  tileAt 0 (X (j + 1) + i + (pitch g - 1) * r) j

private theorem row_coords (h : p ∈ (upright g X r i j).openTile) :
    ∃ u v : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
      p.1 = X (j + 1) + i + (pitch g - 1) * r + u ∧ p.2 = j + v := by
  obtain ⟨u,v,pu,hu,pv,hv,x,y⟩ := inside_tile h
  simp only [Real.cos_zero,Real.sin_zero,mul_one,mul_zero,sub_zero,add_zero] at x y
  exact ⟨u,v,pu,hu,pv,hv,x,y⟩

theorem upright_unique {R : ℕ → ℕ} (h : p ∈ (upright g X (R j) i j).openTile)
    (h' : p ∈ (upright g X (R l) k l).openTile) : i = k ∧ j = l := by
  obtain ⟨u,v,a₁,a₂,b₁,b₂,x,y⟩ := row_coords h
  obtain ⟨u',v',c₁,c₂,d₁,d₂,x',y'⟩ := row_coords h'
  have eq := index_eq b₁ b₂ d₁ d₂ (y.symm.trans y')
  subst l
  exact ⟨index_eq a₁ a₂ c₁ c₂ (by linarith only [x,x']),rfl⟩

/-- The left edge in the sheared coordinate clears every active column. -/
theorem row_left (hg : 0 < g) (cut : Rising X s g B)
    (ri : r ≤ i) (h : p ∈ (upright g X r i j).openTile) :
    s + r * pitch g < p.1 - g * p.2 ∧ p.2 < (j : ℝ) + 1 := by
  obtain ⟨u,v,pu,_,_,hv,x,y⟩ := row_coords h
  have le : (r : ℝ) ≤ i := by exact_mod_cast ri
  have ht : p.2 < (j : ℝ) + 1 := by linarith only [y,hv]
  exact ⟨by linarith only [le,x,pu,mul_lt_mul_of_pos_left ht hg,
    cut.lower (by positivity : 0 ≤ (j : ℝ) + 1)],ht⟩

private theorem skip_bounds {u y : ℝ} (hu : 0 < u) (h : skip P B u j < P)
    (hy : (j : ℝ) < y) :
    ((j : ℝ) + 1 - B) * u ≤ skip P B u j ∧
    (skip P B u j : ℝ) ≤ (max (y - B) 0 + 1) * u + 1 := by
  let b := ((j + 1 - B : ℕ) : ℝ)
  have bounds : (j : ℝ) + 1 - B ≤ b ∧ b ≤ max (y - B) 0 + 1 := by
    unfold b
    rcases le_total B (j + 1) with le | le
    · rw [Nat.cast_sub le,Nat.cast_add,Nat.cast_one]
      exact ⟨le_rfl,by linarith only [hy,le_max_left (y - (B : ℝ)) 0]⟩
    · rw [Nat.sub_eq_zero_of_le le,Nat.cast_zero]
      exact ⟨sub_nonpos.mpr (by exact_mod_cast le),by linarith [le_max_right (y - (B : ℝ)) 0]⟩
  have eq : skip P B u j = ⌈b * u⌉₊ := by
    unfold skip at h ⊢
    exact min_eq_right (by omega)
  rw [eq]
  exact ⟨(mul_le_mul_of_nonneg_right bounds.1 hu.le).trans (Nat.le_ceil _),
    (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) hu.le)).le.trans
      (add_le_add (mul_le_mul_of_nonneg_right bounds.2 hu.le) le_rfl)⟩

theorem row_inside (hz : 0 < z) (hg : 0 < g) (hd : 0 < d z g)
    (cut : Rising X s g B) (roof : required z g M B ≤ χ + z * s)
    (ip : i < P) (jm : j < M) (off : skip P B (Z z g) j ≤ i)
    (h : p ∈ (upright g X (skip P B (Z z g) j) i j).openTile) :
    p ∈ region χ z X (clipped X z g B P) := by
  let r := skip P B (Z z g) j
  obtain ⟨u,v,pu,hu,pv,hv,x,y⟩ := row_coords h
  have by' : (j : ℝ) < p.2 := by linarith only [y,pv]
  have py := (Nat.cast_nonneg j).trans_lt by'
  have ip' : (i : ℝ) + 1 ≤ P := by exact_mod_cast ip
  have jm' : (j : ℝ) + 1 ≤ M := by exact_mod_cast jm
  have ht : p.2 < (j : ℝ) + 1 := by linarith only [y,hv]
  obtain ⟨l,t⟩ := cut.slopes py.le ht.le
  obtain ⟨lo,hi⟩ := skip_bounds (Z_pos hz hg hd) (off.trans_lt ip) by'
  refine ⟨py,?_,?_,?_⟩
  · have step := mul_le_mul_of_nonneg_right lo (mul_pos hz (pitch_pos g)).le
    rw [mul_assoc,Z_mul hz] at step
    have le : (r : ℝ) ≤ i := by exact_mod_cast off
    have left : s + g * (j + 1) + r * pitch g < p.1 := by
      linarith only [x,le,pu,cut.lower (by positivity : 0 ≤ (j : ℝ) + 1)]
    have enough : ((j : ℝ) + 1) * d z g ≤ M * a g * d z g + (j + 1) * q g * d z g := by
      unfold q
      linarith only [mul_le_mul_of_nonneg_right jm' (mul_pos (a_pos g) hd).le]
    have eq : ((j : ℝ) + 1) * d z g = (j + 1) * (1 - z * g) := rfl
    have fee : 0 < lift z g := mul_pos hd (mul_pos hg (a_pos g))
    unfold required at roof
    linarith only [ht,step,roof,fee,enough,eq,mul_lt_mul_of_pos_left left hz]
  · linarith only [x,l,pu,Nat.cast_nonneg (α := ℝ) i,
      mul_nonneg (sub_nonneg.mpr (pitch_gt hg).le) (Nat.cast_nonneg (α := ℝ) r)]
  · apply clearance hz hg hd (Nat.cast_le.mpr (off.trans ip.le)) hi
    linarith only [x,t,hu,ip',mul_lt_mul_of_pos_left by' hg]

end SquarePacking.WastedSpace.BelowInteger.Block
