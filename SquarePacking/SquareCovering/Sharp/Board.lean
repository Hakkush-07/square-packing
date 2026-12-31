module

public import SquarePacking.SquareCovering.Sharp.Slabs
public import SquarePacking.SquareCovering.Profile.Schedule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two bands and four ends with the leading terms separated -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Sharp

open Construction Profile

variable {a : Timing} {u L H δ : ℝ}

theorem Scale.z (h : Scale a u) : 2 * a.z * u ^ 8 = 1 := by rw [h.wall, h.square]

theorem band_height (h : Scale a u) (hd : δ ≤ 1) (gap : 100 ≤ δ * u ^ 8) :
    ∃ (m : ℕ) (H : ℝ), 0 < m ∧ 0 < H ∧ stretch a.z * H + a.z = m ∧
      0 ≤ δ - m + H ∧ δ - m + H ≤ a.z ^ 2 ∧
      100 ≤ a.t ^ 2 * H ∧ H ≤ 8 * δ * u ^ 16 := by
  have hz := a.zp
  have small : a.z ≤ 1 := by linarith only [a.zt,a.small]
  have room : 4 * a.z ≤ δ := by
    apply le_of_mul_le_mul_right _ (pow_pos h.up 8)
    linarith only [h.z,gap]
  obtain ⟨m,X,mp,xp,he,l,r,lo,_⟩ := height_precise small room
  have tall : 100 ≤ a.t ^ 2 * X := by
    linarith only [gap,mul_le_mul_of_nonneg_right lo (pow_nonneg h.up.le 8),
      congrArg (· * (a.z * X)) h.z,congrArg (· * X) h.wall, mul_nonneg hz.le xp]
  have hp : 0 < X := pos_of_mul_pos_right (by linarith only [tall] : 0 < a.t ^ 2 * X)
    (sq_nonneg _)
  refine ⟨m,X,mp,hp,he,l,r,tall,?_⟩
  have stretch_le : stretch a.z - 1 ≤ a.z := by
    nlinarith only [stretch_sq a.z,stretch_one a.z,hz]
  have y : a.z ^ 2 * X ≤ 2 * δ := by
    have top : (stretch a.z - 1) * X ≤ 1 := by linarith only [he,l,hd,hz]
    linarith only [congrArg (· * X) (stretch_sq a.z),he,l,hz,
      mul_le_mul stretch_le top (mul_nonneg (sub_nonneg.mpr (stretch_one _)) xp) hz.le]
  linarith only [mul_le_mul_of_nonneg_right y (pow_nonneg h.up.le 16),
    congrArg (fun x => x ^ 2 * X) h.z]

def endCost (a : Timing) (u H δ : ℝ) :=
  (2 + 100000000 * u⁻¹) * a.t * H + 20000000 * u ^ 6 + 26 * δ * u ^ 8

theorem board (h : Scale a u) (hl : 1 ≤ L) (de : δ = ⌈L⌉₊ - L)
    (gap : 100 ≤ δ * u ^ 8) (room : 96 * δ * u ^ 16 ≤ L) :
    ∃ H, 0 < H ∧ H ≤ 8 * δ * u ^ 16 ∧
      excess ⊤ L ≤ 2 * L * a.z + 5 * L * a.z ^ 2 + 4 * endCost a u H δ := by
  have hd : δ ≤ 1 := by linarith only [de,Nat.ceil_lt_add_one (zero_le_one.trans hl)]
  have hu := h.up
  have hz := a.zp
  obtain ⟨m,X,mp,xp,he,l,r,tall,high⟩ := band_height h hd gap
  have ce : X ≤ m := by
    linarith only [he, hz, mul_le_mul_of_nonneg_right (stretch_one a.z) xp.le]
  have space : 40 * u ^ 8 + 2 * X + 4 ≤ L := by
    linarith only [room,high,mul_le_mul_of_nonneg_right gap (pow_nonneg hu.le 8),
      one_le_pow₀ (n := 8) h.one]
  refine ⟨X,xp,high,two_bands hl de xp.le l r ?_ (pow_pos hu 8) space ?_⟩
  · simpa using pow_le_pow_left₀ hz.le (show a.z ≤ 1 by linarith only [a.zt,a.small]) 2
  intro Y wide
  refine two_ends (one_le_pow₀ h.one) xp mp he ?_ wide
  intro w lo hi
  have width : 20 ≤ a.t ^ 2 * w := by
    linarith only [mul_le_mul_of_nonneg_left lo (sq_nonneg a.t),h.square]
  have fit : w + a.z * X ≤ 26 * u ^ 8 := by
    linarith only [hi,mul_le_mul_of_nonneg_left high hz.le,
      congrArg (· * (δ * u ^ 8)) h.z,mul_le_mul_of_nonneg_right hd (pow_nonneg hu.le 8)]
  refine (end_cover h width tall ce).mono ?_ (fun _ _ p => p)
  unfold endCost
  linarith only [mul_le_mul fit (show (m : ℝ) - X ≤ δ by linarith only [l])
    (sub_nonneg.mpr ce) (by positivity)]

/-- With `L = 96 δ u²⁰`, the stacks cost at most `96 δ u¹²` to leading
order and the ends cost at most `64 δ u¹²`. -/
theorem optimized (h : Scale a u) (hl : 1 ≤ L) (de : δ = ⌈L⌉₊ - L)
    (gap : 100 ≤ δ * u ^ 8) (eq : L = 96 * δ * u ^ 20) :
    excess ⊤ L ≤ 160 * δ * u ^ 12 + 10000000000 * (δ * u ^ 11 + u ^ 6) := by
  have hu := h.up
  have ht := a.pos
  have hd : 0 ≤ δ := by linarith only [de,Nat.le_ceil L]
  have room : 96 * δ * u ^ 16 ≤ L := by
    linarith only [eq,mul_le_mul_of_nonneg_left
      (show u ^ 16 ≤ u ^ 20 from pow_le_pow_right₀ h.one (by decide)) hd]
  obtain ⟨X,_,high,bill⟩ := board h hl de gap room
  have pay : a.t * X ≤ 8 * δ * u ^ 12 := by
    linarith only [mul_le_mul_of_nonneg_left high ht.le, congrArg (· * (δ * u ^ 12)) h.tilt]
  have stack : 2 * L * a.z = 96 * δ * u ^ 12 := by
    rw [eq]
    linarith only [congrArg (· * (δ * u ^ 12)) h.z]
  have overshoot : L * a.z ^ 2 = 24 * δ * u ^ 4 := by
    rw [eq]
    linarith only [congrArg (fun x => x ^ 2 * (δ * u ^ 4)) h.z]
  unfold endCost at bill
  linarith only [bill,pay,stack,overshoot,mul_le_mul_of_nonneg_left pay (inv_pos.mpr hu).le,
    congrArg (· * (δ * u ^ 11)) h.inv,pow_pos hu 6,
    mul_le_mul_of_nonneg_left (show u ^ 4 ≤ u ^ 11 from pow_le_pow_right₀ h.one (by decide)) hd,
    mul_le_mul_of_nonneg_left (show u ^ 8 ≤ u ^ 11 from pow_le_pow_right₀ h.one (by decide)) hd,
    mul_nonneg hd (pow_nonneg hu.le 11)]

end SquarePacking.SquareCovering.Sharp
