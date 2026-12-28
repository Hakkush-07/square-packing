module

public import SquarePacking.WastedSpace.FourAngles.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The consecutive slots occupied by each reset row -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

namespace Pulse

variable {f : Frame} (u : Pulse f)


def L (i : ℕ) := ⌊u.a * i + 1/2⌋₊
def I (j : ℕ) := ⌈u.u (j + 1/2) / f.t⌉₊
def left (j : ℕ) := f.t * (j + 1/2) < u.a

theorem L_range (i : ℕ) :
    u.a * i - 1/2 < u.L i ∧ (u.L i : ℝ) ≤ u.a * i + 1/2 := by
  have a := mul_nonneg u.limits.1 (Nat.cast_nonneg (α := ℝ) i)
  unfold L
  exact ⟨by linarith only [Nat.lt_floor_add_one (u.a * i + 1/2)], Nat.floor_le (by linarith)⟩

theorem L_shift {i k : ℕ} (h : i ≤ k) :
    (u.L i : ℝ) ≤ u.L k ∧ (u.L k : ℝ) - u.L i ≤ (k : ℝ) - i := by
  have ik : (i : ℝ) ≤ k := by exact_mod_cast h
  have a := mul_le_of_le_one_left (sub_nonneg.mpr ik)
    (show u.a ≤ 1 by linarith [u.limits.2,f.ht])
  have b : (u.L k : ℝ) + i < u.L i + (k : ℝ) + 1 := by
    linarith only [(u.L_range i).1,(u.L_range k).2,a]
  have c : u.L k + i < u.L i + k + 1 := by exact_mod_cast b
  have d : (u.L k : ℝ) + i ≤ u.L i + (k : ℝ) := by exact_mod_cast Nat.le_of_lt_succ c
  have e : u.L i ≤ u.L k := Nat.floor_mono
    (by linarith only [mul_le_mul_of_nonneg_left ik u.limits.1])
  exact ⟨by exact_mod_cast e,by linarith only [d]⟩

theorem I_range (j : ℕ) :
    u.u (j + 1/2) ≤ f.t * u.I j ∧ f.t * u.I j < u.u (j + 1/2) + f.t := by
  have a := (div_le_iff₀ f.ht).mp (Nat.le_ceil (u.u (j + 1/2) / f.t))
  have b := Nat.ceil_lt_add_one (div_nonneg (u.range (j+1/2)).1 f.ht.le)
  have c := (lt_div_iff₀ f.ht).mp (sub_lt_iff_lt_add.mpr b)
  unfold I
  constructor <;> linarith only [a,c]

theorem I_le (h : Scale f) (j : ℕ) : u.I j ≤ f.m := by
  rw [I,Nat.ceil_le,div_le_iff₀ f.ht,mul_comm,h.tm]
  exact (u.range _).2

theorem slot (h : Scale f) {i j : ℕ} (hj : j < f.m) :
    i < u.I j ↔ u.a * i < j + (1/2 : ℝ) ∧
      j + (1/2 : ℝ) < f.m - (1-u.a) * i := by
  have a : (j : ℝ) + 1 ≤ f.m := by exact_mod_cast hj
  have b : f.t * (j + 1/2) < 1 := by
    exact (mul_lt_mul_of_pos_left (by linarith : (j : ℝ) + 1/2 < f.m) f.ht).trans_eq h.tm
  rw [I, Nat.lt_ceil, lt_div_iff₀ f.ht, u.active (by positivity) b]
  have p := mul_lt_mul_iff_right₀ f.ht (b := u.a * i) (c := j + (1/2 : ℝ))
  have q := mul_lt_mul_iff_right₀ f.ht (b := j + (1/2 : ℝ)) (c := f.m - (1-u.a)*i)
  rw [← p,← q]
  constructor <;> rintro ⟨c,d⟩ <;>
    constructor <;> linarith only [c,d,h.tm]

theorem active_slot (h : Scale f) {i j : ℕ} (hj : j < f.m) (a : i < u.I j) :
    (u.L i : ℝ) ≤ j ∧ j + (1/2 : ℝ) < f.m - (1-u.a)*i := by
  obtain ⟨b,c⟩ := (u.slot h hj).mp a
  have d : (u.L i : ℝ) < j + (1 : ℝ) := by linarith only [b,(u.L_range i).2]
  have e : u.L i < j + 1 := by exact_mod_cast d
  exact ⟨by exact_mod_cast Nat.le_of_lt_succ e,c⟩

theorem inactive (h : Scale f) {i j : ℕ} (hj : j < f.m) (b : u.I j ≤ i) :
    (u.left j → j + (1 : ℝ) ≤ u.L i) ∧
    (¬ u.left j → (f.m : ℝ) - (1-u.a)*i ≤ j + 1/2) := by
  have c := u.I_le h j
  have im : (u.I j : ℝ) ≤ f.m := by exact_mod_cast c
  have k := mt (u.slot h hj (i := u.I j)).mpr (lt_irrefl (u.I j))
  have ik : (u.I j : ℝ) ≤ i := by exact_mod_cast b
  have side : u.left j ↔ j + (1/2 : ℝ) < u.a * f.m := by
    unfold left
    rw [← mul_lt_mul_iff_right₀ f.ht (b := (j : ℝ)+1/2) (c := u.a * f.m),
      mul_left_comm f.t u.a,h.tm,mul_one]
  have p := sub_nonneg.mpr (show u.a ≤ 1 by linarith [u.limits.2,f.ht])
  constructor
  · intro l
    have r : u.a * u.I j ≥ j + (1/2 : ℝ) := le_of_not_gt fun g =>
      k ⟨g,by linarith only [side.mp l,mul_le_mul_of_nonneg_left im p]⟩
    have e : j + 1 ≤ u.L i := by
      unfold L
      apply Nat.le_floor
      push_cast
      linarith only [r,mul_le_mul_of_nonneg_left ik u.limits.1]
    exact_mod_cast e
  · intro l
    have e := not_lt.mp (mt side.mpr l)
    by_contra! d
    have strict : (u.I j : ℝ) < f.m := by
      by_contra! g
      have eq := le_antisymm im g
      have w := mul_le_mul_of_nonneg_left ik p
      rw [eq] at w
      linarith only [w,e,d]
    have z : u.a * u.I j < j + (1/2 : ℝ) := by
      rcases u.limits.1.eq_or_lt with t | t
      · rw [← t]; linarith [Nat.cast_nonneg (α := ℝ) j]
      · exact (mul_lt_mul_of_pos_left strict t).trans_le e
    exact k ⟨z,by linarith only [d,mul_le_mul_of_nonneg_left ik p]⟩

end Pulse

end SquarePacking.WastedSpace.FourAngles
