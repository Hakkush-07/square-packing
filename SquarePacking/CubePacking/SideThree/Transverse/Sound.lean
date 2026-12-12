module

public import SquarePacking.CubePacking.SideThree.Transverse.Blend

/-! # Soundness of the separating combinations on the full parameter cells -/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.Transverse

open TwentyTwo
noncomputable section
open Patch.Oblique (cosine sine denom)

set_option maxHeartbeats 2500000 in
-- Expand the affine score in the four homogeneous coordinates.
theorem linear_a (d : Case) (m : Mix) (b g : V ℝ) (u y z : ℝ) :
    Linear (fun a => eval (score d m a b g) u y z) := by
  intro p
  simp only [eval, score, X, Y, Z, pick]
  ring

set_option maxHeartbeats 2500000 in
-- Expand the affine score in the four homogeneous coordinates.
theorem linear_b (d : Case) (m : Mix) (a g : V ℝ) (u y z : ℝ) :
    Linear (fun b => eval (score d m a b g) u y z) := by
  intro p
  simp only [eval, score, X, Y, Z, pick]
  ring

set_option maxHeartbeats 2500000 in
-- Expand the affine score in the four homogeneous coordinates.
theorem linear_g (d : Case) (m : Mix) (a b : V ℝ) (u y z : ℝ) :
    Linear (fun g => eval (score d m a b g) u y z) := by
  intro p
  simp only [eval, score, X, Y, Z, pick]
  ring

private theorem int_score (d : Case) (m : Mix) (a b g : V ℤ) :
    (score d m a b g).real = score d m a.real b.real g.real := by
  simp [score, V.real, X, Y, Z, pick, signOf, bit, apply_ite (Int.cast (R := ℝ))]

structure Centre (u y z : ℝ) : Prop where
  first : u ∈ Set.Icc (115 : ℝ) 250
  second : y ∈ Set.Icc (170 : ℝ) 200
  height : z ∈ Set.Icc (0 : ℝ) 97

private theorem affine {x : ℝ} {l r : ℤ} (h : (l : ℝ) ≤ x ∧ x ≤ r) (k : ℤ) :
    (k : ℝ) * x ≤ (max (l * k) (r * k) : ℤ) := by
  rw [Int.cast_max, Int.cast_mul, Int.cast_mul, mul_comm]
  rcases le_total 0 (k : ℝ) with a | a
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_right h.2 a)
  · exact le_max_of_le_left (mul_le_mul_of_nonpos_right h.1 a)

theorem accepts_eval {p : V ℤ} {u y z : ℝ} (h : Centre u y z) (t : accepts p) :
    eval p.real u y z ≤ 0 := by
  have h₁ := affine (l := 115) (r := 250) (x := u) (by norm_num; exact h.first) p.x
  have h₂ := affine (l := 170) (r := 200) (x := y) (by norm_num; exact h.second) p.y
  have h₃ := affine (l := 0) (r := 97) (x := z) (by norm_num; exact h.height) p.z
  rw [zero_mul] at h₃
  apply (add_le_add_left (add_le_add (add_le_add h₁ h₂) h₃) (p.w : ℝ)).trans
  exact_mod_cast of_decide_eq_true t

structure Angles (a b g A B U V' c s : ℝ) : Prop where
  ax : cosine a = A * denom a
  ay : sine a = B * denom a
  bx : cosine b = U * denom b
  by' : sine b = V' * denom b
  gx : cosine g = c * denom g
  gy : sine g = s * denom g

def Box.has (q : Box) (a b g : ℝ) :=
  q.a.Contains a ∧ q.b.Contains b ∧ q.g.Contains g

theorem Box.split {q : Box} {a b g : ℝ} (h : q.has a b g) (i : Axis) :
    (q.cut i false).has a b g ∨ (q.cut i true).has a b g := by
  obtain ⟨ha, hb, hg⟩ := h
  fin_cases i
  · exact ha.cut.imp (fun t => ⟨t, hb, hg⟩) (fun t => ⟨t, hb, hg⟩)
  · exact hb.cut.imp (fun t => ⟨ha, t, hg⟩) (fun t => ⟨ha, t, hg⟩)
  · exact hg.cut.imp (fun t => ⟨ha, hb, t⟩) (fun t => ⟨ha, hb, t⟩)

theorem Tree.sound {q : Box} {d : Case} {a b g A B U W c s u y z : ℝ}
    (t : Tree) (ok : t.check d q) (h : q.has a b g) (he : Angles a b g A B U W c s)
    (hz : Centre u y z) :
    ∃ m : Mix, 0 < m.chord + m.face + m.shift ∧ (d.useShift = true ∨ m.shift = 0) ∧
    eval (score d m (unit A B) ⟨U, W, U * W, 1⟩ (unit c s)) u y z ≤ 0 := by
  induction t generalizing q with
  | leaf m =>
    change checkLeaf q d m = true at ok
    obtain ⟨hp, hs, hh⟩ := of_decide_eq_true ok
    refine ⟨m, hp, hs, ?_⟩
    apply Range.quad_nonpos h.1 he.ax he.ay (linear_a _ _ _ _ u y z)
    intro i
    apply Range.quart_nonpos h.2.1 he.bx he.by' (linear_b _ _ _ _ u y z)
    intro j
    apply Range.quad_nonpos h.2.2 he.gx he.gy (linear_g _ _ _ _ u y z)
    intro k
    rw [← int_score]
    exact accepts_eval hz (hh i j k)
  | split i _ _ l r =>
    simp only [Tree.check, Bool.and_eq_true] at ok
    exact (Box.split h i).elim (l ok.1) (r ok.2)

end

end SquarePacking.CubePacking.Seventeen.Transverse
