module

public import SquarePacking.WastedSpace.FourAngles.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Summing columns over a linear lower bound on their lengths -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

variable {f : Frame} {U : Set Point}

theorem stack_sum_for {A : Set ℝ} (h0 : 0 ∈ A) (U : Set Point) (x B M : ℝ) (n : ℕ)
    (cols : ∀ i < n, Fits A
      {z | z ∈ U ∧ x+i < z.1 ∧ z.1 < x+i+1} (B + M * i)) :
    Fits A U (n * B + M * n * (n - 1) / 2) := by
  suffices Fits A {z | z ∈ U ∧ z.1 < x+n} (n * B + M * n * (n - 1) / 2) from
    this.mono (fun _ h => h.1) le_rfl
  induction n with
  | zero =>
    apply (Fits.grid (A := A) h0 0 0).mono
    · rintro z ⟨a,b,_⟩
      simp at b
      linarith
    · simp
  | succ n ih =>
    have t := ih (fun i hi => cols i (Nat.lt_succ_of_lt hi))
    have s := t.add (T := {z | z ∈ U ∧ z.1 < x+n+1}) (cols n (Nat.lt_succ_self _))
      (fun z h => ⟨h.1,by linarith [h.2]⟩) (fun z h => ⟨h.1,h.2.2⟩)
      (fun z h g => h.2.not_ge g.2.1.le)
    push_cast
    rw [← add_assoc x]
    exact s.lower (le_of_eq (by ring))

theorem stack_for {A : Set ℝ} (h0 : 0 ∈ A) {U : Set Point} (x y : ℝ) (n : ℕ)
    (inside : ∀ z : Point, x < z.1 → z.1 < x+1 → y < z.2 → z.2 < y+n → z ∈ U) :
    Fits A {z | z ∈ U ∧ x < z.1 ∧ z.1 < x+1} n := by
  have base : Fits A (box 1 n) n := by
    simpa using Fits.grid (A := A) h0 1 n
  apply base.move x y
  rintro z ⟨a,b,c,d⟩
  refine ⟨inside _ ?_ ?_ ?_ ?_,?_,?_⟩ <;> dsimp <;> linarith

theorem rounded_stack_for {A : Set ℝ} (h0 : 0 ∈ A) {U : Set Point} (x y b : ℝ)
    (inside : ∀ z : Point, x < z.1 → z.1 < x+1 → y < z.2 → z.2 < y+b+1 → z ∈ U) :
    Fits A {z | z ∈ U ∧ x < z.1 ∧ z.1 < x+1} b := by
  apply (stack_for h0 x y ⌊b+1⌋₊ _).lower (by linarith [Nat.lt_floor_add_one (b+1)])
  intro z a c d e
  rcases le_or_gt 0 (b+1) with pos | neg
  · exact inside z a c d (by linarith [Nat.floor_le pos])
  · rw [Nat.floor_of_nonpos neg.le,Nat.cast_zero] at e
    linarith

theorem stack_sum (f : Frame) (U : Set Point) (x B M : ℝ) (n : ℕ)
    (cols : ∀ i < n, Fits (angles f : Set ℝ)
      {z | z ∈ U ∧ x+i < z.1 ∧ z.1 < x+i+1} (B + M * i)) :
    Fits (angles f : Set ℝ) U (n * B + M * n * (n - 1) / 2) :=
  stack_sum_for (by simp [angles]) U x B M n cols

theorem stack (f : Frame) {U : Set Point} (x y : ℝ) (n : ℕ)
    (inside : ∀ z : Point, x < z.1 → z.1 < x+1 → y < z.2 → z.2 < y+n → z ∈ U) :
    Fits (angles f : Set ℝ) {z | z ∈ U ∧ x < z.1 ∧ z.1 < x+1} n :=
  stack_for (by simp [angles]) x y n inside

theorem rounded_stack (f : Frame) {U : Set Point} (x y b : ℝ)
    (inside : ∀ z : Point, x < z.1 → z.1 < x+1 → y < z.2 → z.2 < y+b+1 → z ∈ U) :
    Fits (angles f : Set ℝ) {z | z ∈ U ∧ x < z.1 ∧ z.1 < x+1} b :=
  rounded_stack_for (by simp [angles]) x y b inside

theorem msub (f : Frame) : ((f.m - 2 : ℕ) : ℝ) = f.m - 2 := by
  have p : 2 ≤ f.m := by exact_mod_cast (show (2 : ℝ) ≤ f.m by linarith [f.mlarge])
  rw [Nat.cast_sub p]
  norm_num

end SquarePacking.WastedSpace.FourAngles
