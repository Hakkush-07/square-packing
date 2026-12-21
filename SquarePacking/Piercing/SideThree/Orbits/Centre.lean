module

public import SquarePacking.Piercing.SideThree.Orbits.Boundary
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two opposite centre perturbations

Rotate about the (1, 1, 1) diagonal with opposite senses. In the rotating
frame add a smaller displacement parallel to (1, 1, -1), also with opposite
signs. This breaks ties on a face and rules out both axial vertices.
Each motion can be repeated 32 times in the incidence table.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open SquarePacking.HypercubePacking

namespace SquarePacking.Piercing.SideThree.Orbits.Motion

def scaleC (t : ℝ) := 2 * t ^ 2 / (1 + 3 * t ^ 4)

def rot (d t x y z : ℝ) :=
  x + scaleC t * (d * (y - z) + t ^ 2 * (y + z - 2 * x))

def centre (d t : ℝ) : Test := fun x y z =>
  Box (1 / 2) (rot d t x y z + scaleC t * t * d)
    (rot d t y z x + scaleC t * t * d) (rot d t z x y - scaleC t * t * d)

private theorem orth (d t x y z : ℝ) (hd : d ^ 2 = 1) :
    rot d t x y z ^ 2 + rot d t y z x ^ 2 + rot d t z x y ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  unfold rot scaleC
  field_simp
  linear_combination
    4 * t ^ 4 * ((y - z) ^ 2 + (z - x) ^ 2 + (x - y) ^ 2) * hd

private theorem centre_model (d t : ℝ) (hd : d ^ 2 = 1) : Model (centre d t) := by
  let s := scaleC t
  let a := 1 - 2 * s * t ^ 2
  let b := s * (d + t ^ 2)
  let c := s * (-d + t ^ 2)
  have hx (x y z : ℝ) : row ![a, b, c] x y z = rot d t x y z := by
    simp [row, a, b, c, s, rot]
    ring
  have hy (x y z : ℝ) : row ![c, a, b] x y z = rot d t y z x := by
    simp [row, a, b, c, s, rot]
    ring
  have hz (x y z : ℝ) : row ![b, c, a] x y z = rot d t z x y := by
    simp [row, a, b, c, s, rot]
    ring
  have h := model_box.change ![a, b, c] ![c, a, b] ![b, c, a] (s * t * d) (s * t * d) (-(s * t * d))
    (fun x y z => by rw [hx, hy, hz]; exact orth d t x y z hd)
  simp only [hx, hy, hz, ← sub_eq_add_neg] at h
  exact h

private theorem centre_inside {d : ℝ} (hd : d ^ 2 = 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Inside (centre d t) := by
  have hf : ContinuousAt (fun t => |scaleC t * t * d|) 0 := by
    unfold scaleC
    fun_prop (disch := positivity)
  filter_upwards [near hf continuousAt_const (by norm_num [scaleC] :
    |scaleC 0 * 0 * d| < 1 / 4)] with t ht
  rintro x y z ⟨ha, hb, hc⟩
  obtain ⟨hl, hu⟩ := abs_lt.mp ht
  have a := abs_le.mp ha
  have b := abs_le.mp hb
  have c := abs_le.mp hc
  have r (u : ℝ) (lo : -(3 / 4) ≤ u) (hi : u ≤ 3 / 4) : u ^ 2 ≤ 9 / 16 := by
    nlinarith
  have hs : x ^ 2 + y ^ 2 + z ^ 2 ≤ 27 / 16 := by
    rw [← orth d t x y z hd]
    have h₁ := r (rot d t x y z) (by linarith) (by linarith)
    have h₂ := r (rot d t y z x) (by linarith) (by linarith)
    have h₃ := r (rot d t z x y) (by linarith) (by linarith)
    linarith
  simp only [Box, abs_le]
  constructor
  · constructor <;> nlinarith [sq_nonneg z, sq_nonneg y]
  constructor <;> constructor <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]

def central (d : ℝ) : Test := fun x y z =>
  Box (1 / 2) x y z ∧ Allows x (d * (y - z)) d ∧ Allows y (d * (z - x)) d ∧
    Allows z (d * (x - y)) (-d)

private theorem entry (d r x y z : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), |rot d t x y z + scaleC t * t * r| ≤ 1 / 2 →
      |x| ≤ 1 / 2 ∧ Allows x (d * (y - z)) r := by
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < scaleC t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    unfold scaleC
    positivity
  have hf : ContinuousAt (fun t => rot d t x y z + scaleC t * t * r) 0 := by
    unfold rot scaleC
    fun_prop (disch := positivity)
  filter_upwards [limit_slab hf, allows_of_eq (f := fun t => rot d t x y z + scaleC t * t * r)
    (x := x) (a := d * (y - z)) (b := r) (g := fun t => r + t * (y + z - 2 * x))
    hs (by fun_prop) (by ring) (fun t => by unfold rot; ring)] with t h₁ h₂ h
  exact ⟨by simpa [rot, scaleC] using h₁ h, h₂ h⟩

theorem centre_spec (d : ℝ) (hd : d ^ 2 = 1) : Perturbs (centre d) (central d) where
  model t := centre_model d t hd
  inside := centre_inside hd
  limit x y z := by
    filter_upwards [entry d d x y z, entry d d y z x, entry d (-d) z x y] with t a b c h
    obtain ⟨u, v, w⟩ := h
    obtain ⟨i, j⟩ := a u
    obtain ⟨k, l⟩ := b v
    obtain ⟨m, n⟩ := c (by simpa [sub_eq_add_neg] using w)
    exact ⟨⟨i, k, m⟩, j, l, n⟩

/-- Each coordinate reaching a face removes at least half the centre copies. -/
def centreBound (x y z : ℝ) : ℕ :=
  32 * (2 - (Prism.hit (1 / 2 ≤ x) + Prism.hit (1 / 2 ≤ y) + Prism.hit (1 / 2 ≤ z)))

private theorem one_motion {x y z d : ℝ} (hp : central d x y z) (hd : d = 1 ∨ d = -1) :
    Prism.hit (1 / 2 ≤ |x|) + Prism.hit (1 / 2 ≤ |y|) + Prism.hit (1 / 2 ≤ |z|) ≤ 1 := by
  obtain ⟨⟨hx, hy, hz⟩, ha, hb, hc⟩ := hp
  have lim {r : ℝ} (hr : |r| ≤ 1 / 2) (h : 1 / 2 ≤ |r|) :
      r = 1 / 2 ∨ r = -(1 / 2) := abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp (le_antisymm hr h)
  have a := lim hx
  have b := lim hy
  have c := lim hz
  have xx := abs_le.mp hx
  have yy := abs_le.mp hy
  have zz := abs_le.mp hz
  rcases hd with rfl | rfl <;> simp only [Allows, one_mul, neg_mul, neg_neg] at ha hb hc <;>
    simp only [Prism.hit] <;> grind

theorem centre_count (x y z : ℝ) :
    32 * (Prism.hit (central 1 x y z) + Prism.hit (central (-1) x y z)) ≤
      centreBound |x| |y| |z| := by
  have h₁ := fun h : central 1 x y z => one_motion h (.inl rfl)
  have h₂ := fun h : central (-1) x y z => one_motion h (.inr rfl)
  have both (h : central 1 x y z) (k : central (-1) x y z) :
      |x| < 1 / 2 ∧ |y| < 1 / 2 ∧ |z| < 1 / 2 := by
    simp only [central, Box, Allows, one_mul, neg_mul, neg_neg, abs_le] at h k
    simp only [abs_lt]
    grind
  simp only [centreBound, Prism.hit] at h₁ h₂ ⊢
  grind

end SquarePacking.Piercing.SideThree.Orbits.Motion
