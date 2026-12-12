module

public import SquarePacking.CubePacking.SideThree.Transverse.Sound
public import SquarePacking.CubePacking.SideThree.Transverse.Certificate

/-! # Combining the chord, face, shifted-point and wall inequalities -/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.Transverse

open TwentyTwo
noncomputable section
open Patch.Oblique (Circle)

structure Rotation where
  A : ℝ
  B : ℝ
  U : ℝ
  W : ℝ
  c : ℝ
  s : ℝ
  ab : Circle A B
  uw : Circle U W
  cs : Circle c s

namespace Rotation
variable (r : Rotation)

def first := unit r.A r.B
def second : V ℝ := ⟨r.U, r.W, r.U * r.W, 1⟩
def third := unit r.c r.s
def x := X r.first r.second r.third
def y := Y r.first r.second r.third
def z := Z r.first r.second r.third

def gap := (r.U + r.W) / 2 - r.s * r.U * r.W

def chord (d : Case) (u y : ℝ) :=
  bit d.along * r.B * u + bit d.across * r.A * (29 / 50 - y) - r.gap

def facet (e : Bool) (i : Axis) (p q : ℝ) :=
  r.x i * p + signOf e * r.y i * q

def face (d : Case) (u y z : ℝ) :=
  signOf d.facePos * r.facet d.positive d.face u y + r.z d.face * z - 1 / 2

def shift (d : Case) (u y z : ℝ) :=
  signOf d.shiftPos * r.facet d.positive d.shift (u - 1 / 10) (y - 1 / 2) +
    r.z d.shift * (3 / 5 - z) - 1 / 2

def wall (u : ℝ) (p : ℝ) := 2 - 2 * u - (r.x 0 - r.x 1 + p)

theorem score_eq (d : Case) (m : Mix) (u y z : ℝ) :
    eval (score d m r.first r.second r.third) (500 * u) (500 * y) (500 * z) =
      500 * (m.chord * r.chord d u y + m.face * r.face d u y z + m.shift * r.shift d u y z +
        m.left * r.wall u (r.x 2) + m.right * r.wall u (-(r.x 2))) := by
  unfold chord face shift facet wall gap Rotation.x Rotation.y Rotation.z eval score
  simp only [first, second, third, unit]
  ring

theorem wall_bounds {u : ℝ} (h : u ≤ 1 - (|r.x 0| + |r.x 1| + |r.x 2|) / 2) :
    0 ≤ r.wall u (r.x 2) ∧ 0 ≤ r.wall u (-(r.x 2)) := by
  unfold wall
  constructor <;> linarith only [h, le_abs_self (r.x 0), neg_le_abs (r.x 1),
    le_abs_self (r.x 2), neg_le_abs (r.x 2)]

private theorem strict {i j k : ℕ} (h : 0 < i + j + k) {p q t : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ht : k = 0 ∨ 0 < t) :
    0 < i * p + j * q + k * t := by
  by_cases hk : k = 0
  · rw [hk, Nat.cast_zero, zero_mul, add_zero]
    rcases Nat.eq_zero_or_pos i with h₁ | h₁
    · have h₂ : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
      rw [h₁, Nat.cast_zero, zero_mul, zero_add]
      exact mul_pos h₂ hq
    · exact add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast h₁) hp)
        (mul_nonneg (by positivity) hq.le)
  · have hk' : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hk' (ht.resolve_left hk))

/-- Every rotation has half-angle parameters in the initial subdivision box. -/
theorem exists_angles :
    ∃ a b g, root.has a b g ∧ Angles a b g r.A r.B r.U r.W r.c r.s := by
  obtain ⟨a, ha, _, hA, hB⟩ := r.ab.parameter
  obtain ⟨b, hb, _, hU, hW⟩ := r.uw.parameter
  obtain ⟨g, hg, _, hc', hs'⟩ := r.cs.parameter
  have rootmem : root.has a b g := by
    have hit {x : ℝ} (h : x ∈ Set.Icc (0 : ℝ) 1) : Range.Contains ⟨0, scale⟩ x := by
      norm_num [Range.Contains, scale]
      constructor <;> linarith [h.1, h.2]
    exact ⟨hit ha, hit hb, hit hg⟩
  exact ⟨a, b, g, rootmem, hA, hB, hU, hW, hc', hs'⟩

theorem exclude {u y z : ℝ} (cen : Centre (500 * u) (500 * y) (500 * z))
    (hw : u ≤ 1 - (|r.x 0| + |r.x 1| + |r.x 2|) / 2)
    {d : Case} (cert : ∃ t : Tree, t.check d root)
    (hc : 0 < r.chord d u y) (hf : 0 < r.face d u y z)
    (hs : d.useShift = true → 0 < r.shift d u y z) : False := by
  obtain ⟨t, ht⟩ := cert
  obtain ⟨a, b, g, rootmem, angles⟩ := r.exists_angles
  obtain ⟨m, hp, hk, he⟩ := t.sound ht rootmem angles cen
  change eval (score d m r.first r.second r.third) _ _ _ ≤ _ at he
  rw [r.score_eq] at he
  have pos := strict hp hc hf (t := r.shift d u y z) (hk.symm.imp_right hs)
  have w := r.wall_bounds hw
  linarith only [he, pos, mul_nonneg (Nat.cast_nonneg (α := ℝ) m.left) w.1,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m.right) w.2]

end Rotation
end

end SquarePacking.CubePacking.Seventeen.Transverse
