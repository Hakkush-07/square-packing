module

public import SquarePacking.CubePacking.Seventeen.EdgeSegments.Verified
public import SquarePacking.CubePacking.Seventeen.Transverse.Exclude

/-! # Separating the face miss from a short-segment miss -/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.EdgeSegments

open TwentyTwo Transverse

noncomputable section

set_option maxHeartbeats 2500000 in
-- Expand the affine form in the four homogeneous coordinates.
private theorem linear_a (d : Test) (m : Mix) (b g : V ℝ) (u y z : ℝ) :
    Linear (fun a => eval (form d m a b g) u y z) := by
  intro p
  simp only [eval, form, X, Y, Z, pick]
  ring

set_option maxHeartbeats 2500000 in
-- Expand the affine form in the four homogeneous coordinates.
private theorem linear_b (d : Test) (m : Mix) (a g : V ℝ) (u y z : ℝ) :
    Linear (fun b => eval (form d m a b g) u y z) := by
  intro p
  simp only [eval, form, X, Y, Z, pick]
  ring

set_option maxHeartbeats 2500000 in
-- Expand the affine form in the four homogeneous coordinates.
private theorem linear_g (d : Test) (m : Mix) (a b : V ℝ) (u y z : ℝ) :
    Linear (fun g => eval (form d m a b g) u y z) := by
  intro p
  simp only [eval, form, X, Y, Z, pick]
  ring

private theorem int_form (d : Test) (m : Mix) (a b g : V ℤ) :
    (form d m a b g).real = form d m a.real b.real g.real := by
  simp [form, V.real, X, Y, Z, pick, signOf, bit, apply_ite (Int.cast (R := ℝ))]

theorem sound {q : Box} {d : Test} {a b g A B U W c s u y z : ℝ}
    (t : Tree) (ok : check d t q) (h : q.has a b g) (he : Angles a b g A B U W c s)
    (hz : Centre u y z) :
    ∃ m : Mix, 0 < m.chord + m.face ∧
    eval (form d m (unit A B) ⟨U, W, U * W, 1⟩ (unit c s)) u y z ≤ 0 := by
  induction t generalizing q with
  | leaf m =>
    change leaf q d m = true at ok
    obtain ⟨hp, hh⟩ := of_decide_eq_true ok
    refine ⟨m, hp, ?_⟩
    apply Range.quad_nonpos h.1 he.ax he.ay (linear_a _ _ _ _ u y z)
    intro i
    apply Range.quart_nonpos h.2.1 he.bx he.by' (linear_b _ _ _ _ u y z)
    intro j
    apply Range.quad_nonpos h.2.2 he.gx he.gy (linear_g _ _ _ _ u y z)
    intro k
    rw [← int_form]
    exact accepts_eval hz (hh i j k)
  | split i _ _ l r =>
    simp only [check, Bool.and_eq_true] at ok
    exact (Box.split h i).elim (l ok.1) (r ok.2)

variable (r : Rotation)

def cap (y : ℝ) := 37 / 125 - 3 / 10 * y

def front (u y : ℝ) :=
  r.x 0 * u + r.y 0 * y + r.z 0 * cap y - 1 / 2

def endpoint (d : Test) (u y : ℝ) :=
  signOf d.xPos * r.x d.col * u + signOf d.yPos * r.y d.col * (3 / 5 - y) +
    r.z d.col * (cap y + 93 / 500) - 1 / 2

theorem form_eq (d : Test) (m : Mix) (u y z : ℝ) :
    eval (form d m r.first r.second r.third) (500 * u) (500 * y) (500 * z) =
      500 * (m.chord * (10 * endpoint r d u y) + m.face * (10 * front r u y) +
        m.left * r.wall u (r.x 2) + m.right * r.wall u (-(r.x 2))) := by
  unfold endpoint front cap Rotation.wall Rotation.x Rotation.y Rotation.z eval form
  simp only [Rotation.first, Rotation.second, Rotation.third, unit]
  ring

theorem exclude {u y z : ℝ} (cen : Centre (500 * u) (500 * y) (500 * z))
    (hw : u ≤ 1 - (|r.x 0| + |r.x 1| + |r.x 2|) / 2)
    {d : Test} (cert : ∃ t : Tree, check d t root)
    (hc : 0 < endpoint r d u y) (hf : 0 < front r u y) : False := by
  obtain ⟨t, ht⟩ := cert
  obtain ⟨a, ha, _, hA, hB⟩ := r.ab.parameter
  obtain ⟨b, hb, _, hU, hW⟩ := r.uw.parameter
  obtain ⟨g, hg, _, hc', hs'⟩ := r.cs.parameter
  have rootmem : root.has a b g := by
    have hit {x : ℝ} (h : x ∈ Set.Icc (0 : ℝ) 1) : Range.Contains ⟨0, scale⟩ x := by
      norm_num [Range.Contains, scale]
      constructor <;> linarith [h.1, h.2]
    exact ⟨hit ha, hit hb, hit hg⟩
  obtain ⟨m, hp, he⟩ := sound t ht rootmem ⟨hA, hB, hU, hW, hc', hs'⟩ cen
  change eval (form d m r.first r.second r.third) _ _ _ ≤ _ at he
  rw [form_eq] at he
  have pos : 0 < m.chord * (10 * endpoint r d u y) + m.face * (10 * front r u y) := by
    rcases Nat.eq_zero_or_pos m.chord with hh | hh
    · have ht : 0 < m.face := by omega
      rw [hh, Nat.cast_zero, zero_mul, zero_add]
      positivity
    · positivity
  have w := r.wall_bounds hw
  linarith only [he, pos, mul_nonneg (Nat.cast_nonneg (α := ℝ) m.left) w.1,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m.right) w.2]

end

end SquarePacking.CubePacking.Seventeen.EdgeSegments
