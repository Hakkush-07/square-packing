module

public import SquarePacking.CubePacking.Seventeen.FaceTest.Test
public import SquarePacking.CubePacking.SideThree.Transverse.Cases

/-! # Interpolation of the face certificates over each region -/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.FaceTest

open TwentyTwo Transverse

noncomputable section
open Nineteen Patch

set_option maxHeartbeats 2500000 in
-- Expand the affine form in the four homogeneous coordinates.
private theorem linear_a (d : Branch) (m : Mix) (b g : V ℝ) (u y z : ℝ) :
    Linear (fun a => eval (form d m a b g) u y z) := by
  intro p
  simp only [eval, form, X, Y, pick]
  ring

set_option maxHeartbeats 2500000 in
-- Expand the affine form in the four homogeneous coordinates.
private theorem linear_b (d : Branch) (m : Mix) (a g : V ℝ) (u y z : ℝ) :
    Linear (fun b => eval (form d m a b g) u y z) := by
  intro p
  cases h : d.first <;> simp only [eval, form, X, Y, pick, h, Bool.false_eq_true,
    ↓reduceIte] <;> ring

set_option maxHeartbeats 2500000 in
-- Expand the affine form in the four homogeneous coordinates.
private theorem linear_g (d : Branch) (m : Mix) (a b : V ℝ) (u y z : ℝ) :
    Linear (fun g => eval (form d m a b g) u y z) := by
  intro p
  simp only [eval, form, X, Y, pick]
  ring

private theorem int_form (d : Branch) (m : Mix) (a b g : V ℤ) :
    (form d m a b g).real = form d m a.real b.real g.real := by
  simp [form, V.real, X, Y, pick, signOf, bit, apply_ite (Int.cast (R := ℝ))]


private theorem bound {x : ℝ} {r : ℤ} (hx : 0 ≤ x) (hr : x ≤ r) (k : ℤ) :
    (k : ℝ) * x ≤ (max 0 (r*k) : ℤ) := by
  rw [Int.cast_max, Int.cast_zero, Int.cast_mul, mul_comm]
  rcases le_total 0 (k : ℝ) with h | h
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_right hr h)
  exact le_max_of_le_left (mul_nonpos_of_nonneg_of_nonpos hx h)

theorem sound {q : Box} {d : Branch} {a b g A B U W c s u y : ℝ}
    (t : Tree) (test : check d t q) (h : q.has a b g) (he : Angles a b g A B U W c s)
    (hu : u ∈ Set.Icc (0 : ℝ) 200) (hy : y ∈ Set.Icc (0 : ℝ) 207) :
    ∃ m : Mix, 0 < m.chord + m.face ∧
    eval (form d m (unit A B) ⟨U, W, U * W, 1⟩ ⟨c, s, c * s, 1⟩) u y 0 ≤ 0 := by
  induction t generalizing q with
  | leaf m =>
    change leaf q d m = true at test
    obtain ⟨hp, hh⟩ := of_decide_eq_true test
    refine ⟨m, hp, ?_⟩
    apply Range.quad_nonpos h.1 he.ax he.ay (linear_a _ _ _ _ u y 0)
    intro i
    apply Range.quart_nonpos h.2.1 he.bx he.by' (linear_b _ _ _ _ u y 0)
    intro j
    apply Range.quart_nonpos h.2.2 he.gx he.gy (linear_g _ _ _ _ u y 0)
    intro k
    rw [← int_form]
    have test := of_decide_eq_true (hh i j k)
    generalize form d m (q.a.quad i) (q.b.quart j) (q.g.quart k) = p at test ⊢
    simp only [eval, V.real, mul_zero, add_zero]
    have a := bound hu.1 (r := 200) (by norm_num; exact hu.2) p.x
    have b := bound hy.1 (r := 207) (by norm_num; exact hy.2) p.y
    apply (add_le_add_left (add_le_add a b) (p.w : ℝ)).trans
    exact_mod_cast test
  | split i _ _ l r =>
    simp only [check, Bool.and_eq_true] at test
    exact (Box.split h i).elim (l test.1) (r test.2)

end

end SquarePacking.CubePacking.Seventeen.FaceTest
