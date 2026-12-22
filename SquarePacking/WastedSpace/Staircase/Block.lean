module

public import SquarePacking.WastedSpace.Staircase.Parameters
public import SquarePacking.WastedSpace.Staircase.Layers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing a block and accounting for the area of a repeated step

The area comparison includes the two upright columns between blocks. It uses
the change in trapezoid area directly, without integrating a polygon.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.Staircase

namespace Frame

variable (f : Frame)

def angles : Set ℝ := {0, f.β, f.γ}
def X (z : Point) := z.1 - f.t * z.2
def Y (z : Point) := z.2 - f.s * z.1
def Z (z : Point) := z.2 - f.σ * z.1
def trapezoid (W h : ℝ) : Set Point :=
  {z | 0 < z.1 ∧ f.X z < W ∧ 0 < z.2 ∧ z.2 < h}
def area (W h : ℝ) := W * h + f.t * h ^ 2 / 2

theorem Z_eq (z : Point) : f.Z z = f.Y z + f.t * z.1 := by
  unfold Z Y σ; ring

theorem rise_eq (r : ℕ) : f.rise r = f.M + (r : ℝ) + 4 * f.p + 2 * f.s := rfl

theorem rise_hi (r : ℕ) : f.rise r ≤ f.m + (r : ℝ) + 1 + 12 * f.p := by
  rw [f.rise_eq]
  linarith [f.Mhi, f.shi, f.pnn]

theorem rise_lo (r : ℕ) : f.m + (r : ℝ) + 1 ≤ f.rise r := by
  rw [f.rise_eq]
  linarith [f.Mlo, f.sp, f.pnn]

theorem width_pos {W : ℝ} (h : f.w ≤ W) : 2 < W := by
  linarith [f.wlo, f.mlarge, f.pnn]

theorem width_le {W : ℝ} (h : W < f.w + f.t) : W ≤ f.m := by
  linarith [f.whi, f.psmall, f.small]

end Frame

/-- The integer number of upper rows is chosen so the next block has an
admissible width again. -/
structure Block (f : Frame) where
  W : ℝ
  r : ℕ
  width : W ∈ Ico f.w (f.w + f.t)
  rle : r ≤ f.m
  rlo : (f.m : ℝ) - 6 - f.m * f.p ≤ r

namespace Block

variable {f : Frame}

theorem choose {ν W : ℝ} (pos : 0 < ν) (le : ν ≤ f.t) (ml : 1 ≤ ν * f.m)
    (hW : W ∈ Ico f.w (f.w + ν)) :
    ∃ b : Block f, b.W = W ∧ W - 2 + ν * f.rise b.r ∈ Ico f.w (f.w + ν) := by
  let z := ⌈(2 + f.w - W) / ν - f.M - 4 * f.p - 2 * f.s⌉
  have h := width_reset ν f.w W f.M f.p f.s pos
  change W - 2 + ν * (f.M + (z : ℝ) + 4 * f.p + 2 * f.s) ∈ Ico f.w (f.w + ν) at h
  have lo : (f.m : ℝ) - 6 - f.m * f.p ≤ z := by
    apply le_of_mul_le_mul_left _ pos
    have u : f.M + 4 * f.p + 2 * f.s ≤ (f.m : ℝ) + 2 := by
      linarith [f.Mhi, f.shi, f.psmall]
    have mh := (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)).trans f.mhi
    linarith only [h.1, hW.2, mh, mul_le_mul_of_nonneg_left u pos.le, pos,
      mul_le_mul_of_nonneg_right ml f.pnn]
  have hi : (z : ℝ) ≤ f.m := by
    apply le_of_mul_le_mul_left _ pos
    have u : (f.m : ℝ) + 1 ≤ f.M + 4 * f.p + 2 * f.s := by
      linarith [f.Mlo, f.pnn, f.sp]
    linarith only [h.2, hW.1, ml, mul_le_mul_of_nonneg_left u pos.le]
  have nn : 0 ≤ z := by
    have q := mul_le_mul_of_nonneg_left f.psmall (Nat.cast_nonneg f.m)
    exact_mod_cast (show 0 ≤ (z : ℝ) by linarith [f.mlarge])
  have eq : (z.toNat : ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg nn
  refine ⟨⟨W, z.toNat, ⟨hW.1, by linarith [hW.2]⟩, ?_, by rwa [eq]⟩, rfl, ?_⟩
  · exact_mod_cast (show (z.toNat : ℝ) ≤ f.m by rwa [eq])
  · change W - 2 + ν * f.rise z.toNat ∈ _
    rwa [f.rise_eq, eq]

variable (b : Block f)

def region : Set Point :=
  {z | 0 < z.1 ∧ f.X z < b.W ∧ 0 < f.Y z ∧ f.Y z < f.H b.r}

def count : ℝ := (f.m : ℝ) ^ 2 + b.r * ((f.m : ℝ) + 1)

theorem r_le : (b.r : ℝ) ≤ f.m := by exact_mod_cast b.rle
theorem rise_le : f.rise b.r ≤ 2 * f.m + 2 := by
  linarith [f.rise_hi b.r, b.r_le, f.psmall]
theorem rise_ge : (f.m : ℝ) ≤ f.rise b.r := by
  linarith [f.rise_lo b.r, Nat.cast_nonneg (α := ℝ) b.r]

theorem height {z : Point} (hz : z ∈ b.region) : z.2 < 4 * f.m := by
  obtain ⟨hx, hX, _, hY⟩ := hz
  have sw : f.s < 1 / 100 := by linarith [f.shi, f.psmall]
  have hH : f.H b.r ≤ 3 * f.m := by
    have h := b.rise_le
    unfold Frame.rise at h
    linarith [f.mlarge, f.sp]
  have hy : z.2 < 3 * f.m + z.1 / 100 := by
    unfold Frame.Y at hY
    linarith [mul_le_mul_of_nonneg_right sw.le hx.le]
  by_contra! he
  have y0 : 0 ≤ z.2 := by linarith [f.mlarge]
  unfold Frame.X at hX
  linarith [f.width_le b.width.2, mul_le_mul_of_nonneg_right f.small y0, f.mlarge]

/-- Area lost by one step including the two strips, measured at the
actual slope ν. The width A includes the allowance for the difference
between the slopes of the columns and the wall. -/
theorem area_step (h : ℝ) {ν A : ℝ} (le : ν ≤ f.t)
    (wu : A ≤ (f.m : ℝ) - 1 + 9 * f.p) (reset : ν * f.rise b.r ≤ 2 + ν) :
    A * h + ν * h ^ 2 / 2 ≤ b.count + 2 * (h - f.rise b.r) +
      (A - 2 + ν * f.rise b.r) * (h - f.rise b.r) +
      ν * (h - f.rise b.r) ^ 2 / 2 + 45 * f.m * f.p := by
  let u := f.rise b.r
  have hu : 0 ≤ u := le_trans (Nat.cast_nonneg _) b.rise_ge
  have hh : ν * u ^ 2 / 2 ≤ u + 2 := by
    have tu : ν * u ≤ 2 + ν := reset
    linarith [mul_le_mul_of_nonneg_right tu hu, f.small]
  have pu : f.p * u ≤ 3 * f.m * f.p := by
    have e : u ≤ 3 * f.m := by unfold u; linarith [b.rise_le, f.mlarge]
    linarith [mul_le_mul_of_nonneg_left e f.pnn]
  have mu := mul_le_mul_of_nonneg_left (f.rise_hi b.r) (Nat.cast_nonneg f.m)
  change (f.m : ℝ) * u ≤ _ at mu
  unfold count
  dsimp only [u] at hu mu hh pu
  linarith only [mul_le_mul_of_nonneg_right wu hu, mu, hh, pu, b.rlo, f.mp]

end Block

end SquarePacking.WastedSpace.Staircase
