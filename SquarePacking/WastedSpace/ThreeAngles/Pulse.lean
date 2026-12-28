module

public import SquarePacking.WastedSpace.ThreeAngles.Schedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reindexing the ramp and tent for three orientations -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.ThreeAngles

open Staircase

/-- The same ramp and skew tent as in the four-orientation wall, sampled
at vertical step t and horizontal step q. -/
structure Pulse (F : Layout) extends FourAngles.Pulse F.pos

namespace Pulse

variable {F : Layout} (u : Pulse F)

def L (i : ℕ) := ⌊u.a * (3/2 * (i : ℝ)) + 1/2⌋₊
def I (j : ℕ) := ⌈u.u (j + 1/2) / F.neg.t⌉₊
def left (j : ℕ) := F.pos.t * (j + 1/2) < u.a

theorem L_range (i : ℕ) :
    u.a * (3/2 * (i : ℝ)) - 1/2 < u.L i ∧
      (u.L i : ℝ) ≤ u.a * (3/2 * (i : ℝ)) + 1/2 := by
  have a := mul_nonneg u.limits.1 (show 0 ≤ 3/2 * (i : ℝ) by positivity)
  unfold L
  exact ⟨by linarith only [Nat.lt_floor_add_one (u.a * (3/2 * (i : ℝ)) + 1/2)],
    Nat.floor_le (by linarith)⟩

theorem L_shift {i k : ℕ} (h : i ≤ k) :
    (u.L i : ℝ) ≤ u.L k ∧ (u.L k : ℝ) - u.L i ≤ 2*((k : ℝ) - i) := by
  have ik : (i : ℝ) ≤ k := by exact_mod_cast h
  have a := mul_le_of_le_one_left (sub_nonneg.mpr ik)
    (show u.a ≤ 1 by linarith [u.limits.2,F.pos.ht])
  have b : (u.L k : ℝ) + 2*i < u.L i + 2*(k : ℝ) + 1 := by
    linarith only [(u.L_range i).1,(u.L_range k).2,a,ik]
  have c : u.L k + 2*i < u.L i + 2*k + 1 := by exact_mod_cast b
  have d : (u.L k : ℝ) + 2*i ≤ u.L i + 2*(k : ℝ) := by
    exact_mod_cast Nat.le_of_lt_succ c
  have e : u.L i ≤ u.L k := Nat.floor_mono
    (by linarith only [mul_le_mul_of_nonneg_left ik u.limits.1])
  exact ⟨by exact_mod_cast e,by linarith only [d]⟩

theorem I_range (j : ℕ) :
    u.u (j + 1/2) ≤ F.neg.t * u.I j ∧ F.neg.t * u.I j < u.u (j + 1/2) + F.neg.t := by
  have a := (div_le_iff₀ F.neg.ht).mp (Nat.le_ceil (u.u (j + 1/2) / F.neg.t))
  have b := Nat.ceil_lt_add_one (div_nonneg (u.range (j+1/2)).1 F.neg.ht.le)
  have c := (lt_div_iff₀ F.neg.ht).mp (sub_lt_iff_lt_add.mpr b)
  unfold I
  constructor <;> linarith only [a,c]


theorem I_le (j : ℕ) : u.I j ≤ F.pos.m := by
  rw [I,Nat.ceil_le,div_le_iff₀ F.neg.ht,mul_comm,F.tm]
  linarith [(u.range (j+1/2)).2]

theorem slot {i j : ℕ} (hj : j < F.pos.m) :
    i < u.I j ↔ u.a * (3/2 * (i : ℝ)) < j + (1/2 : ℝ) ∧
      j + (1/2 : ℝ) < F.pos.m - (1-u.a) * (3/2 * (i : ℝ)) := by
  have a : (j : ℝ) + 1 ≤ F.pos.m := by exact_mod_cast hj
  have b : F.pos.t * (j + 1/2) < 1 :=
    (mul_lt_mul_of_pos_left (by linarith : (j : ℝ) + 1/2 < F.pos.m)
      F.pos.ht).trans_eq F.scale.tm
  rw [I, Nat.lt_ceil, lt_div_iff₀ F.neg.ht,u.active (by positivity) b,F.ratio]
  rw [← mul_lt_mul_iff_right₀ F.pos.ht (b := u.a * (3/2 * (i : ℝ))) (c := j + (1/2 : ℝ)),
    ← mul_lt_mul_iff_right₀ F.pos.ht (b := j + (1/2 : ℝ))
      (c := F.pos.m - (1-u.a)*(3/2 * (i : ℝ)))]
  constructor <;> rintro ⟨c,d⟩ <;> constructor <;> linarith only [c,d,F.scale.tm]

theorem active_slot {i j : ℕ} (hj : j < F.pos.m) (a : i < u.I j) :
    (u.L i : ℝ) ≤ j ∧ j + (1/2 : ℝ) < F.pos.m - (1-u.a)*(3/2 * (i : ℝ)) := by
  obtain ⟨b,c⟩ := (u.slot hj).mp a
  have d : (u.L i : ℝ) < j + (1 : ℝ) := by linarith only [b,(u.L_range i).2]
  have e : u.L i < j + 1 := by exact_mod_cast d
  exact ⟨by exact_mod_cast Nat.le_of_lt_succ e,c⟩

theorem inactive {i j : ℕ} (hj : j < F.pos.m) (b : u.I j ≤ i) :
    (u.left j → j + (1 : ℝ) ≤ u.L i) ∧
    (¬ u.left j → (F.pos.m : ℝ) - (1-u.a)*(3/2 * (i : ℝ)) ≤ j + 1/2) := by
  let x := 3/2 * (i : ℝ)
  have k := mt (u.slot hj (i := i)).mpr (not_lt.mpr b)
  have side : u.left j ↔ j + (1/2 : ℝ) < u.a * F.pos.m := by
    unfold left
    rw [← mul_lt_mul_iff_right₀ F.pos.ht (b := (j : ℝ)+1/2) (c := u.a * F.pos.m),
      mul_left_comm F.pos.t u.a,F.scale.tm,mul_one]
  have p := sub_nonneg.mpr (show u.a ≤ 1 by linarith [u.limits.2,F.pos.ht])
  constructor
  · intro l
    have r : u.a * x ≥ j + (1/2 : ℝ) := by
      by_contra! g
      have im : x ≤ F.pos.m := le_of_not_gt fun z =>
        g.not_ge ((side.mp l).le.trans (mul_le_mul_of_nonneg_left z.le u.limits.1))
      apply k
      refine ⟨g,?_⟩
      change (j : ℝ)+1/2 < F.pos.m - (1-u.a)*x
      linarith only [side.mp l,mul_le_mul_of_nonneg_left im p]
    have e : j + 1 ≤ u.L i := by
      unfold L
      apply Nat.le_floor
      push_cast
      unfold x at r
      linarith only [r]
    exact_mod_cast e
  · intro l
    have e := not_lt.mp (mt side.mpr l)
    change (F.pos.m : ℝ) - (1-u.a)*x ≤ j + 1/2
    by_contra! d
    have strict : x < F.pos.m := by
      by_contra! g
      linarith only [mul_le_mul_of_nonneg_left g p,e,d]
    have z : u.a * x < j + (1/2 : ℝ) := by
      rcases u.limits.1.eq_or_lt with t | t
      · rw [← t]; linarith [Nat.cast_nonneg (α := ℝ) j]
      · exact (mul_lt_mul_of_pos_left strict t).trans_le e
    exact k ⟨z,d⟩

end Pulse

end SquarePacking.WastedSpace.ThreeAngles
