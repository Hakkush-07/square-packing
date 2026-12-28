module

public import SquarePacking.Deficiency.Coefficients.Blocks
public import SquarePacking.WastedSpace.Staircase.Regions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Negative inclinations beneath a rising roof

Write g for the positive magnitude of the slope of a tilted tile.
In the coordinate ξ = x − g y the column pitch is √(1 + g²).
Moving one row up activates Z more columns on average, so the slope
of the right cut increases by κ = (pitch − 1) Z.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.BelowInteger.Block

open Staircase

def pitch (g : ℝ) := Real.sqrt (1 + g ^ 2)
def a (g : ℝ) := 1 / pitch g
def q (g : ℝ) := 1 - a g
def d (z g : ℝ) := 1 - z * g
def Z (z g : ℝ) := q g * d z g / (z * pitch g)
def κ (z g : ℝ) := (pitch g - 1) * Z z g
def pad (z g : ℝ) := g + (pitch g - 1) + κ z g
def lift (z g : ℝ) := d z g * (g * a g)

variable {g z : ℝ}

theorem pitch_pos (g : ℝ) : 0 < pitch g := by unfold pitch; positivity

theorem pitch_gt (hg : 0 < g) : 1 < pitch g := by
  unfold pitch
  exact (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mpr (by nlinarith)

theorem pitch_sq (g : ℝ) : pitch g ^ 2 = 1 + g ^ 2 := Real.sq_sqrt (by positivity)

theorem a_pos (g : ℝ) : 0 < a g := one_div_pos.mpr (pitch_pos g)

theorem mul_a (g : ℝ) : pitch g * a g = 1 := by
  unfold a
  exact mul_one_div_cancel (pitch_pos g).ne'

theorem q_pos (hg : 0 < g) : 0 < q g := by
  unfold q a
  exact sub_pos.mpr ((div_lt_iff₀ (pitch_pos g)).mpr (by simpa using pitch_gt hg))

theorem Z_pos (hz : 0 < z) (hg : 0 < g) (hd : 0 < d z g) : 0 < Z z g :=
  div_pos (mul_pos (q_pos hg) hd) (mul_pos hz (pitch_pos g))

theorem Z_mul (hz : 0 < z) (g : ℝ) : Z z g * (z * pitch g) = q g * d z g :=
  div_mul_cancel₀ _ (mul_pos hz (pitch_pos g)).ne'

theorem bend_pos (hz : 0 < z) (hg : 0 < g) (hd : 0 < d z g) : 0 < κ z g :=
  mul_pos (sub_pos.mpr (pitch_gt hg)) (Z_pos hz hg hd)

theorem pad_ge (hz : 0 < z) (hg : 0 < g) (hd : 0 < d z g) : g ≤ pad z g := by
  unfold pad
  linarith [pitch_gt hg,bend_pos hz hg hd]

theorem bend_eq (z g : ℝ) : κ z g = q g ^ 2 * d z g / z := by
  have h : pitch g - 1 = pitch g * q g := by unfold q; rw [mul_sub,mul_one,mul_a]
  unfold κ Z
  rw [h,← mul_div_assoc,show pitch g * q g * (q g * d z g) =
    q g ^ 2 * d z g * pitch g by ring]
  exact mul_div_mul_right _ _ (pitch_pos g).ne'

theorem slope_increment {g f : ℝ} :
    q f - q g = (f - g) * (f + g) / (pitch g * pitch f * (pitch g + pitch f)) := by
  have pg := pitch_pos g
  have pf := pitch_pos f
  unfold q a
  field_simp
  nlinarith only [pitch_sq f,pitch_sq g]

/-- A column starts at height J. Its j-th tile has the same index j as
the upright tile it replaces. -/
def tilted (g s : ℝ) (J i j : ℕ) : UnitSquare :=
  let y := (J : ℝ) + g * a g + ((j : ℝ) - J) * a g
  tileAt (-Real.arctan g) (s + i * pitch g + g * y) y

theorem tilted_coords {s : ℝ} {J i j : ℕ} {p : Point}
    (h : p ∈ (tilted g s J i j).openTile) :
    ∃ u v : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
      p.1 - g * p.2 = s + (i + u) * pitch g ∧
      p.2 = J + (j - (J : ℝ) + v) * a g + (1 - u) * (g * a g) := by
  obtain ⟨u,v,pu,hu,pv,hv,x,y⟩ := inside_tile h
  have cs : Real.cos (-Real.arctan g) = a g := by rw [Real.cos_neg, Real.cos_arctan]; rfl
  have sn : Real.sin (-Real.arctan g) = -(g * a g) := by
    rw [Real.sin_neg,Real.sin_arctan,a,mul_one_div]; rfl
  rw [cs,sn] at x y
  refine ⟨u,v,pu,hu,pv,hv,?_,by linarith only [y]⟩
  have eq : (1 + g ^ 2) * a g = pitch g := by
    rw [← pitch_sq,sq,mul_assoc,mul_a,mul_one]
  rw [x,y]
  linarith only [congrArg (fun b => u * b) eq]

theorem tilted_unique {s : ℝ} {i j k l : ℕ} {J : ℕ → ℕ} {p : Point}
    (h : p ∈ (tilted g s (J i) i j).openTile)
    (h' : p ∈ (tilted g s (J k) k l).openTile) : i = k ∧ j = l := by
  obtain ⟨u,v,a₁,a₂,b₁,b₂,x,y⟩ := tilted_coords h
  obtain ⟨u',v',c₁,c₂,d₁,d₂,x',y'⟩ := tilted_coords h'
  have e := mul_right_cancel₀ (pitch_pos g).ne' (add_left_cancel (x.symm.trans x'))
  have ik := index_eq a₁ a₂ c₁ c₂ e
  subst k
  have uu := add_left_cancel e
  subst u'
  refine ⟨rfl,index_eq b₁ b₂ d₁ d₂ ?_⟩
  apply mul_right_cancel₀ (a_pos g).ne'
  linarith only [y,y']

end SquarePacking.WastedSpace.BelowInteger.Block
