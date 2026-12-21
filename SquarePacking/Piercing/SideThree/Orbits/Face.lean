module

public import SquarePacking.Piercing.SideThree.Orbits.Edge
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The moving face cube

The second rotation has sine 0.499 times the first. Its two transverse
coordinates leave a common open interval free for both prism shapes.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open SquarePacking.HypercubePacking

namespace SquarePacking.Piercing.SideThree.Orbits.Motion

def h (t : ℝ) := 0.499 * s t
def k (t : ℝ) := Real.sqrt (1 - h t ^ 2)
def b (t : ℝ) := 1 - s t * (h t + k t - t ^ 2) / 2
def d (t : ℝ) := 1 / 4 + t

@[simp] theorem h_zero : h 0 = 0 := by simp [h]
@[simp] theorem k_zero : k 0 = 1 := by simp [k]
@[simp] theorem b_zero : b 0 = 1 := by simp [b]

@[fun_prop] theorem h_cont : Continuous h := by unfold h; fun_prop
@[fun_prop] theorem k_cont : Continuous k := by unfold k; fun_prop
@[fun_prop] theorem b_cont : Continuous b := by unfold b; fun_prop
@[fun_prop] theorem d_cont : Continuous d := by unfold d; fun_prop

theorem unit_kh (t : ℝ) : k t ^ 2 + h t ^ 2 = 1 := by
  unfold k
  have pos : 0 ≤ 1 - h t ^ 2 := by
    unfold h
    nlinarith [unit_cs t, sq_nonneg (c t)]
  rw [Real.sq_sqrt pos]
  ring

private def loss (t : ℝ) := 0.499 ^ 2 / (1 + k t)

@[fun_prop] private theorem loss_cont : Continuous loss := by
  unfold loss k h
  fun_prop (disch := intro x; positivity)

private theorem cos_loss (t : ℝ) : k t = 1 - s t ^ 2 * loss t := by
  have pos : 0 < 1 + k t := by unfold k; positivity
  have unit := unit_kh t
  unfold h at unit
  unfold loss
  field_simp
  linarith

def spin (x z t : ℝ) := s t * (x - b t) + c t * (z + d t * s t)

@[fun_prop] theorem spin_cont (x z : ℝ) : Continuous (spin x z) := by unfold spin; fun_prop

def face (t : ℝ) : Test := fun x y z =>
  Box (1 / 2) (c t * (x - b t) - s t * (z + d t * s t))
    (k t * (y - t * s t) + h t * spin x z t)
    (-h t * (y - t * s t) + k t * spin x z t)

def faceLimit : Test := fun x y z =>
  1 / 2 ≤ x ∧ |y| ≤ 1 / 2 ∧ |z| ≤ 1 / 2 ∧
    (x = 1 / 2 → z ≠ 1 / 2) ∧ Allows y (0.499 * z) (-1) ∧
    Allows z (x - 0.75 - 0.499 * y) 1

private theorem face_inside : ∀ᶠ t in 𝓝[>] (0 : ℝ), Inside (face t) := by
  have safe {f : ℝ → ℝ} (hf : Continuous f) (hf₀ : f 0 = 0) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), |f t| < 1 / 2 :=
    near hf.abs.continuousAt continuousAt_const (by simp [hf₀])
  filter_upwards [s_pos, c_pos, near continuousAt_const b_cont.continuousAt
    (by norm_num : (0 : ℝ) < b 0), safe (f := fun t => t * s t) (by fun_prop) (by simp),
    safe (f := fun t => d t * s t) (by fun_prop) (by simp)] with t hs hc hb hy hz
  rintro x y z ⟨ha, hD, hG⟩
  have unit := unit_kh t
  have H : |spin x z t| ≤ h t * (1 / 2) + k t * (1 / 2) := by
    have e : h t * (k t * (y - t * s t) + h t * spin x z t) +
        k t * (-h t * (y - t * s t) + k t * spin x z t) = spin x z t := by
      linear_combination spin x z t * unit
    have m := mix_le hD hG (show 0 ≤ h t by unfold h; positivity)
      (show 0 ≤ k t by unfold k; positivity)
    rwa [e] at m
  have sum : (y - t * s t) ^ 2 + spin x z t ^ 2 ≤ 1 / 2 := by
    have e := small_sq hD
    have f := small_sq hG
    linear_combination e + f - ((y - t * s t) ^ 2 + spin x z t ^ 2) * unit
  have ball := transverse (unit_cs t) ha
    (show spin x z t ^ 2 ≤ 1 / 2 by linarith [sq_nonneg (y - t * s t)])
  refine ⟨wall (axis_le (unit_cs t) hc.le hs.le ha H) (by unfold b c; ring) hb.le, ?_, ?_⟩
  · have ry : |y - t * s t| ≤ 1 := abs_le.mpr (by
      constructor <;> nlinarith [sq_nonneg (spin x z t)])
    have := abs_le.mp ry
    have := abs_lt.mp hy
    exact abs_le.mpr (by constructor <;> linarith)
  · have rz : |z + d t * s t| ≤ 1 := abs_le.mpr (by
      constructor <;> nlinarith [sq_nonneg (x - b t)])
    have := abs_le.mp rz
    have := abs_lt.mp hz
    exact abs_le.mpr (by constructor <;> linarith)

private theorem inner_miss : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    c t * (1 / 2 - b t) - s t * (1 / 2 + d t * s t) < -(1 / 2) := by
  let F := fun t => d t + (t ^ 2 * (1 - t ^ 2) - c t * (0.499 - s t * loss t)) / 2
  have pos : 0 < F 0 := by norm_num [F, d]
  have hf : ContinuousAt F 0 := by unfold F; fun_prop
  filter_upwards [s_pos, near continuousAt_const hf pos] with t hs hF
  have gap := mul_pos (sq_pos_of_pos hs) hF
  have e : -(1 / 2) - (c t * (1 / 2 - b t) - s t * (1 / 2 + d t * s t)) =
      s t ^ 2 * F t := by
    unfold b h c F
    rw [cos_loss]
    unfold c
    ring
  linarith

private def rate (x z t : ℝ) := x - b t - t ^ 2 * z + c t * d t

private theorem spin_eq (x z t : ℝ) : spin x z t = z + s t * rate x z t := by
  unfold spin rate c
  ring

private theorem first_sign (x y z : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    |k t * (y - t * s t) + h t * spin x z t| ≤ 1 / 2 → Allows y (0.499 * z) (-1) := by
  apply allows_of_eq (g := fun t => -k t +
    t * speed t * (0.499 * rate x z t - loss t * y)) s_pos
  · unfold rate
    fun_prop
  · simp
  · intro t
    rw [spin_eq]
    have ek := cos_loss t
    unfold s at ek
    unfold h s
    linear_combination y * ek

private theorem second_sign (x y z : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    |-h t * (y - t * s t) + k t * spin x z t| ≤ 1 / 2 →
      Allows z (x - 0.75 - 0.499 * y) 1 := by
  apply allows_of_eq (g := fun t => 1 + t * (speed t *
    ((h t + k t - t ^ 2) / 2 - t ^ 2 * d t + 0.499 * t - loss t * spin x z t) - z)) s_pos
  · fun_prop
  · simp
  · intro t
    have ek := cos_loss t
    have e := spin_eq x z t
    unfold rate b c d at e
    unfold h s at ek e ⊢
    unfold d
    linear_combination spin x z t * ek + e

theorem face_spec : Perturbs face faceLimit where
  model t := by
    have eq := (((model_box.yz (unit_kh t)).xz (unit_cs t)).shift (b t) (t * s t) (-(d t * s t)))
    simp only [sub_neg_eq_add] at eq
    exact eq
  inside := face_inside
  limit x y z := by
    have ha := limit_slab (f := fun t => c t * (x - b t) - s t * (z + d t * s t)) (by fun_prop)
    have hy := limit_slab (f := fun t => k t * (y - t * s t) + h t * spin x z t) (by fun_prop)
    have hz := limit_slab (f := fun t => -h t * (y - t * s t) + k t * spin x z t) (by fun_prop)
    filter_upwards [ha, hy, hz, inner_miss, first_sign x y z, second_sign x y z]
      with t a u v miss i j hit
    obtain ⟨r, m, n⟩ := hit
    have hx : |x - 1| ≤ 1 / 2 := by simpa using a r
    refine ⟨by linarith [(abs_le.mp hx).1], by simpa using u m, by simpa [spin] using v n,
      ?_, i m, j n⟩
    rintro rfl rfl
    exact miss.not_ge (abs_le.mp r).1

end SquarePacking.Piercing.SideThree.Orbits.Motion
