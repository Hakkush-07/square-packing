module

public import SquarePacking.Piercing.SideThree.Orbits.Sites
import Mathlib.Tactic.Linarith

/-! # The two fixed prism orbits

Each choice of the straight axis leaves two possible orders of the
remaining two coordinates and two signs of the last one.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open SquarePacking.HypercubePacking

namespace SquarePacking.Piercing.SideThree.Orbits.Motion

open Prism

def prism (D : ℝ → ℝ → Prop) : Test := fun x y z => D x z ∧ |y - 1| ≤ 1 / 2

structure Section (D : ℝ → ℝ → Prop) : Prop where
  model : Model (prism D)
  bounds : ∀ {x z}, D x z → 0 < x ∧ x ≤ 3 / 2 ∧ |z| ≤ 3 / 2
  small : ∀ {x z}, D x z → 1 / 2 ≤ |z| → gap x
  two : ∀ {u v}, v ≤ u → tests D u v ≤ 2

private theorem section_model {D : ℝ → ℝ → Prop} {a b u v : ℝ} (unit : a ^ 2 + b ^ 2 = 1)
    (eq : ∀ x z, D x z ↔ |a * (x - u) - b * (z - v)| ≤ 1 / 2 ∧
      |b * (x - u) + a * (z - v)| ≤ 1 / 2) : Model (prism D) := by
  have m := (model_box.xz unit).shift u 1 v
  convert m using 1
  ext x y z
  simp only [prism, eq, Box]
  tauto

theorem diamond_section : Section diamond where
  model := by
    have sq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have pos : 0 < √(2 : ℝ) := by positivity
    apply section_model (a := √2 / 2) (b := √2 / 2) (u := 0.79) (v := 0) (by nlinarith)
    intro x z
    have scale (w : ℝ) : |√2 / 2 * w| ≤ 1 / 2 ↔ |w| ≤ √2 / 2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < √(2 : ℝ) / 2)]
      have hh : √(2 : ℝ) / 2 * (√2 / 2) = 1 / 2 := by nlinarith
      rw [← hh, mul_le_mul_iff_right₀ (by positivity)]
    rw [sub_zero, ← mul_sub, ← mul_add, scale, scale]
    unfold diamond
    simp only [abs_le]
    constructor
    · intro he
      have := neg_le_abs (x - 0.79)
      have := le_abs_self (x - 0.79)
      have := neg_le_abs z
      have := le_abs_self z
      constructor <;> constructor <;> linarith
    · intro he
      rw [abs_eq_max_neg, abs_eq_max_neg]
      simp only [add_max, max_le_iff]
      grind
  bounds := by
    intro x z hx
    have root : √(2 : ℝ) < 1.418 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    unfold diamond at hx
    have := abs_nonneg z
    have := abs_nonneg (x - 0.79)
    have := le_abs_self (x - 0.79)
    have := neg_le_abs (x - 0.79)
    exact ⟨by linarith, by linarith, by linarith⟩
  small := by
    intro x z hx hz
    have root : √(2 : ℝ) < 1.418 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    unfold diamond at hx
    exact ⟨by linarith [neg_le_abs (x - 0.79)], by linarith [le_abs_self (x - 0.79)]⟩
  two := diamond_tests_le_two

theorem tilted_section : Section tilted where
  model := section_model (a := 2211 / 2789) (b := 1700 / 2789)
    (u := 0.771) (v := 0.03) (by norm_num) (fun _ _ => Iff.rfl)
  bounds := by
    rintro x z ⟨a, b⟩
    have := abs_le.mp a
    have := abs_le.mp b
    exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  small := by
    rintro x z ⟨a, b⟩ hz
    have := abs_le.mp a
    have := abs_le.mp b
    rcases le_abs.mp hz with h | h <;> constructor <;> linarith
  two := tilted_tests_le_two

def straight (D : ℝ → ℝ → Prop) (x y z : ℝ) :=
  if 1 / 2 ≤ y then hit (D x z) + hit (D x (-z)) else 0

variable {D : ℝ → ℝ → Prop}

theorem Section.bound (e : Section D) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    oct (prism D) x y z ≤ straight D x y z := by
  have pos (u v w : ℝ) (p : prism D u v w) : 0 < u ∧ 0 < v :=
    ⟨(e.bounds p.1).1, by linarith [(abs_le.mp p.2).1]⟩
  rw [oct_both x y z hx hy pos]
  unfold straight
  split
  · exact Nat.add_le_add (hit_mono fun h => h.1) (hit_mono fun h => h.1)
  · next h =>
      have miss : ¬ |y - 1| ≤ 1 / 2 := fun he => by linarith [(abs_le.mp he).1]
      simp only [pair, hit, prism, miss, and_false, ite_false, add_zero, le_refl]

theorem Section.cube (e : Section D) : Attains 1 fun x y z => hit (prism D x y z) := by
  apply fixed e.model
  rintro x y z ⟨hx, hy⟩
  obtain ⟨p, q, r⟩ := e.bounds hx
  have := abs_le.mp hy
  exact ⟨by rwa [abs_of_pos p], abs_le.mpr ⟨by linarith, by linarith⟩, r⟩

theorem straight_total (D : ℝ → ℝ → Prop) (x y z : ℝ) :
    total (straight D) x y z =
      (if 1 / 2 ≤ x then tests D y z else 0) +
      (if 1 / 2 ≤ y then tests D x z else 0) +
      (if 1 / 2 ≤ z then tests D x y else 0) := by
  unfold total straight tests
  split_ifs <;> omega

theorem Section.outside (e : Section D) {x : ℝ} (hx : 1 / 2 ≤ x) (miss : ¬gap x) :
    tests D x (1 / 2) = 0 := by
  have a : ¬ D x (1 / 2) := fun p => miss (e.small p (le_abs_self _))
  have b : ¬ D x (-(1 / 2)) := fun p => miss (e.small p (by rw [abs_neg]; exact le_abs_self _))
  have c : ¬ D (1 / 2) x := fun p => by linarith [(e.small p (hx.trans (le_abs_self _))).1]
  have d : ¬ D (1 / 2) (-x) := fun p => by
    linarith [(e.small p (by rw [abs_neg]; exact hx.trans (le_abs_self _))).1]
  simp only [tests, hit, a, b, c, d, ite_false, add_zero]

end SquarePacking.Piercing.SideThree.Orbits.Motion
