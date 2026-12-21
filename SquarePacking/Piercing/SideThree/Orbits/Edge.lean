module

public import SquarePacking.Piercing.SideThree.Orbits.Boundary
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The moving edge cube

Use t² as half-angle tangent. Factoring by the positive sine keeps the
strict signs visible even at the two endpoints of the limiting slab.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open SquarePacking.HypercubePacking

namespace SquarePacking.Piercing.SideThree.Orbits.Motion

def speed (t : ℝ) := 2 / (1 + t ^ 4)
def s (t : ℝ) := t ^ 2 * speed t
def c (t : ℝ) := 1 - t ^ 2 * s t

@[simp] theorem s_zero : s 0 = 0 := by simp [s]
@[simp] theorem c_zero : c 0 = 1 := by simp [c]

@[fun_prop] theorem speed_cont : Continuous speed := by
  unfold speed
  fun_prop (disch := intro x; positivity)
@[fun_prop] theorem s_cont : Continuous s := by unfold s; fun_prop
@[fun_prop] theorem c_cont : Continuous c := by unfold c; fun_prop

theorem unit_cs (t : ℝ) : c t ^ 2 + s t ^ 2 = 1 := by
  unfold c s speed
  field_simp
  ring

theorem s_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < s t := by
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  unfold s speed
  positivity

theorem c_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < c t :=
  near continuousAt_const c_cont.continuousAt (by simp)

theorem mix_le {x y a b u v : ℝ} (hx : |x| ≤ u) (hy : |y| ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a * x + b * y| ≤ a * u + b * v := by
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

theorem axis_le {x z a b u : ℝ} (unit : a ^ 2 + b ^ 2 = 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : |a * x - b * z| ≤ 1 / 2) (k : |b * x + a * z| ≤ u) :
    |x| ≤ a * (1 / 2) + b * u := by
  have e : a * (a * x - b * z) + b * (b * x + a * z) = x := by
    linear_combination x * unit
  exact e ▸ mix_le h k ha hb

theorem transverse {x z a b u : ℝ} (unit : a ^ 2 + b ^ 2 = 1)
    (h : |a * x - b * z| ≤ 1 / 2) (k : (b * x + a * z) ^ 2 ≤ u) :
    x ^ 2 + z ^ 2 ≤ 1 / 4 + u := by
  have e : (a * x - b * z) ^ 2 + (b * x + a * z) ^ 2 = x ^ 2 + z ^ 2 := by
    linear_combination (x ^ 2 + z ^ 2) * unit
  rw [← e]
  exact add_le_add (by nlinarith [sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2]) k

theorem small_sq {x : ℝ} (hx : |x| ≤ 1 / 2) : x ^ 2 ≤ 1 / 4 := by
  nlinarith [sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2]

theorem wall {x b u : ℝ} (hx : |x - b| ≤ u) (fit : b + u = 3 / 2) (hb : 0 ≤ b) :
    |x| ≤ 3 / 2 := by
  obtain ⟨l, r⟩ := abs_le.mp hx
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def edgeX (t : ℝ) := 1 - s t * (1 - t ^ 2) / 2

@[fun_prop] theorem edgeX_cont : Continuous edgeX := by unfold edgeX; fun_prop

def edge (t : ℝ) : Test := fun x y z =>
  Box (1 / 2) (c t * (x - edgeX t) - s t * z) (y - 1) (s t * (x - edgeX t) + c t * z)

def edgeLimit : Test := fun x y z =>
  1 / 2 ≤ x ∧ 1 / 2 ≤ y ∧ |z| ≤ 1 / 2 ∧
    (z = 1 / 2 → 1 / 2 < x ∧ x < 1) ∧ (z = -(1 / 2) → 1 ≤ x)

private theorem edge_inside : ∀ᶠ t in 𝓝[>] (0 : ℝ), Inside (edge t) := by
  filter_upwards [s_pos, c_pos, near continuousAt_const edgeX_cont.continuousAt
    (by norm_num [edgeX] : (0 : ℝ) < edgeX 0)] with t hs hc hb
  rintro x y z ⟨a, b, k⟩
  have xx := axis_le (unit_cs t) hc.le hs.le a k
  refine ⟨wall xx (by unfold edgeX c; ring) hb.le, ?_, ?_⟩
  · have := abs_le.mp b
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have w := transverse (unit_cs t) a (small_sq k)
    exact abs_le.mpr (by constructor <;> nlinarith [sq_nonneg (x - edgeX t)])

private theorem edge_inner :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), c t * (1 / 2 - edgeX t) - s t * (1 / 2) < -(1 / 2) := by
  filter_upwards [s_pos, self_mem_nhdsWithin,
    near (f := fun t : ℝ => t ^ 2) (g := fun _ => 1) (by fun_prop) continuousAt_const
      (by norm_num)] with t hs ht h
  change 0 < t at ht
  have pos := mul_pos (mul_pos (sq_pos_of_pos ht) (sq_pos_of_pos hs)) (sub_pos.mpr h)
  unfold edgeX c
  linarith

private theorem edge_end (x z : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), |s t * (x - edgeX t) + c t * z| ≤ 1 / 2 →
      (z = 1 / 2 → x < 1) ∧ (z = -(1 / 2) → 1 ≤ x) := by
  let g := fun t => speed t * (1 - t ^ 2) / 2 - z
  have guard : ∀ᶠ t in 𝓝[>] (0 : ℝ), z = 1 / 2 → 0 < g t := by
    by_cases h : z = 1 / 2
    · have pos : 0 < g 0 := by norm_num [g, speed, h]
      exact (near continuousAt_const (by unfold g; fun_prop : ContinuousAt g 0) pos).mono
        fun _ ht _ => ht
    · exact .of_forall fun _ eq => (h eq).elim
  have step := allows_of_eq (f := fun t => s t * (x - edgeX t) + c t * z)
    (x := z) (a := x - 1) (b := 0) (g := fun t => t * g t)
    s_pos (by unfold g; fun_prop) (by simp) (fun t => by unfold edgeX c g s; ring)
  filter_upwards [step, guard, s_pos, self_mem_nhdsWithin] with t hh hg hs ht he
  change 0 < t at ht
  obtain ⟨u, v⟩ := hh he
  constructor
  · intro hz
    rcases u hz with h | ⟨h, _⟩
    · linarith
    have hp := mul_pos hs (mul_pos (sq_pos_of_pos ht) (hg hz))
    have upper := (abs_le.mp he).2
    unfold g at hp
    unfold edgeX c s at upper
    unfold s at hp
    rw [hz] at hp upper
    rw [show x = 1 by linarith] at upper
    linarith
  · intro hz
    rcases v hz with h | h <;> linarith

theorem edge_spec : Perturbs edge edgeLimit where
  model t := by
    have h := (model_box.xz (unit_cs t)).shift (edgeX t) 1 0
    simp only [sub_zero] at h
    exact h
  inside := edge_inside
  limit x y z := by
    have h₁ := limit_slab (f := fun t => c t * (x - edgeX t) - s t * z) (by fun_prop)
    have h₂ := limit_slab (f := fun t => s t * (x - edgeX t) + c t * z) (by fun_prop)
    filter_upwards [h₁, h₂, edge_inner, edge_end x z] with t h k inner last hit
    obtain ⟨a, b, r⟩ := hit
    have hx : |x - 1| ≤ 1 / 2 := by simpa [edgeX] using h a
    have lx := (abs_le.mp hx).1
    have ly := (abs_le.mp b).1
    refine ⟨by linarith, by linarith, by simpa using k r, fun hz => ⟨?_, (last r).1 hz⟩, (last r).2⟩
    have lower := (abs_le.mp a).1
    rw [hz] at lower
    by_contra! small
    rw [show x = 1 / 2 by linarith] at lower
    exact inner.not_ge lower

end SquarePacking.Piercing.SideThree.Orbits.Motion
