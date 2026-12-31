module

public import SquarePacking.SquareCovering.Profile.Hessian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Smoothing one tilt level at its reciprocal length scale -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering.Profile

open Rigidity Rigidity.Current Fourier


abbrev X : Point := (1, 0)
abbrev Y : Point := (0, 1)
def Axis (v : Point) : Prop := v = X ∨ v = Y

variable {V A s : ℝ} {b g : Point → ℝ} {m : ℕ}

structure Charge (s V A : ℝ) (r : Point → ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ r p
  high : ∀ p, r p ≤ A * s ^ 2
  cost : Cost r (A * V)

theorem Charge.plus {B : ℝ} {r u : Point → ℝ} (h : Charge s V A r) (k : Charge s V B u) :
    Charge s V (A+B) (fun p => r p + u p) :=
  ⟨fun p => add_nonneg (h.nonneg p) (k.nonneg p),
    fun p => by rw [add_mul]; exact add_le_add (h.high p) (k.high p),
    by rw [add_mul]; exact h.cost.add k.cost⟩

private theorem charge {u : Point → ℝ} {c B : ℝ} (hc : 0 ≤ c) (h : Cost u B)
    (high : ∀ p, c * ‖u p‖ ≤ A * s ^ 2) (le : c * B ≤ A * V) :
    Charge s V A (fun p => c * ‖u p‖) := by
  refine ⟨fun _ => by positivity, high, ⟨h.int.norm.const_mul c, ?_⟩⟩
  simp only [norm_mul, Real.norm_of_nonneg hc, norm_norm, integral_const_mul]
  exact (mul_le_mul_of_nonneg_left h.le hc).trans le

structure Layer (s V A : ℝ) (g F r : Point → ℝ) : Prop where
  regular : ContDiff ℝ 2 F
  range : ∀ p, F p ∈ Icc (0 : ℝ) 1
  bill : Charge s V A r
  near : ∀ p, s ^ 2 * ‖F p - ramp s (g p)‖ ≤ r p
  grad : ∀ v, Axis v → ∀ p, s * ‖D v F p‖ ≤ r p
  second : ∀ v, Axis v → ∀ w, Axis w → ∀ p, ‖D w (D v F) p‖ ≤ r p

private theorem derivative_charge (hm : 0 < (m : ℝ)) (hs : 0 < s)
    (ms : 1 ≤ m * s) (move : Moves b (V / s)) (pos : 0 ≤ V)
    (mb : Measurable b) (bb : ∀ p, ‖b p‖ ≤ 1)
    {v : Point} (hg : Tap (gradient .vertical m v) m (A / m)) (ha : 0 ≤ A) :
    Charge s V A (fun p => s * ‖D v (smooth .vertical m b) p‖) := by
  apply charge hs.le (move.grad hm (by positivity) mb bb hg)
  · intro p
    rw [smooth_deriv .vertical hm (local_of_bound mb bb)]
    apply (mul_le_mul_of_nonneg_left (hg.act_le bb zero_le_one _) hs.le).trans
    rw [mul_one, ← mul_div_assoc, div_le_iff₀ hm]
    linarith only [mul_le_mul_of_nonneg_left ms (by positivity : 0 ≤ A * s)]
  · exact le_of_eq (by field_simp)

private theorem second_charge (hm : 0 < (m : ℝ)) (hs : 0 < s)
    (ms : 1 ≤ m * s) (move : Moves b (V / s)) (pos : 0 ≤ V)
    (mb : Measurable b) (bb : ∀ p, ‖b p‖ ≤ 1) (v w : Point) :
    Charge s V (mass v w) (fun p => ‖D w (D v (smooth .vertical m b)) p‖) := by
  obtain ⟨a, d⟩ := hess_bounds hm move (by positivity) mb bb v w
  have z : 0 ≤ mass v w := integral_nonneg fun _ => norm_nonneg _
  suffices e : Charge s V (mass v w) (fun p => 1 * ‖D w (D v (smooth .vertical m b)) p‖) by
    simpa using e
  apply charge zero_le_one a
  · intro p
    rw [one_mul]
    apply (d p).trans
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) ms) z]
  · field_simp
    linarith only [mul_le_mul_of_nonneg_left ms (mul_nonneg z pos)]

theorem smooth_layer :
    ∃ A ≥ (1 : ℝ), ∀ {s V : ℝ} {g : Point → ℝ}, 0 < s → s ≤ 1 → 0 ≤ V →
      Measurable g → Moves (ramp s ∘ g) (V / s) → ∃ F r, Layer s V A g F r := by
  obtain ⟨B, hb, grad⟩ := gradient_bounds
  let A := 2 + B + B + mass X X + mass X Y + mass Y X + mass Y Y
  have z (v w) : 0 ≤ mass v w := integral_nonneg fun _ => norm_nonneg _
  refine ⟨A, by unfold A; linarith only [hb, z X X, z X Y, z Y X, z Y Y],
    fun {s V g} hs one pos mg move => ?_⟩
  let b := ramp s ∘ g
  have mb : Measurable b := by unfold b ramp; fun_prop
  have bb (p) : ‖b p‖ ≤ 1 := by
    change ‖ramp s (g p)‖ ≤ 1
    rw [Real.norm_of_nonneg (ramp_range hs _).1]
    exact (ramp_range hs _).2
  let m := ⌈1/s⌉₊
  have hm : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity : 0 < 1/s) (Nat.le_ceil _)
  have ms : 1 ≤ m * s := (div_le_iff₀ hs).mp (Nat.le_ceil _)
  have mt : m * s ≤ 2 := by
    have a : (m : ℝ) ≤ 2/s := by
      apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/s)).le.trans
      field_simp
      linarith only [one]
    exact (le_div_iff₀ hs).mp a
  let F := smooth .vertical m b
  have fr (p) : F p ∈ Icc (0 : ℝ) 1 := by
    refine ⟨integral_nonneg fun x => mul_nonneg (profile_nonneg ..) (ramp_range hs _).1,
      (le_abs_self _).trans ?_⟩
    exact (Real.norm_eq_abs _ ▸ smooth_le .vertical hm bb p : |F p| ≤ 1)
  have d : Charge s V 2 (fun p => s ^ 2 * ‖F p - b p‖) := by
    apply charge (sq_nonneg s) (move.change hm (by positivity) mb bb .vertical)
    · intro p
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans
        (by linarith only [smooth_le .vertical hm bb p, bb p])) (sq_nonneg _)
    · field_simp
      linarith only [mul_le_mul_of_nonneg_right mt pos]
  obtain ⟨dx, dy⟩ := grad .vertical hm
  have cd {v} (h : Tap (gradient .vertical m v) m (B/m)) :=
    derivative_charge hm hs ms move pos mb bb h hb.le
  have dd := second_charge hm hs ms move pos mb bb
  have bill := (((((d.plus (cd dx)).plus (cd dy)).plus
    (dd X X)).plus (dd X Y)).plus (dd Y X)).plus (dd Y Y)
  refine ⟨F, _, smooth_two hm (local_of_bound mb bb), fr, bill, ?_, ?_, ?_⟩
  · intro p
    change s ^ 2 * ‖F p - b p‖ ≤ _
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity))
       (by positivity)) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · rintro v (rfl | rfl) p <;> dsimp only [F, b, X, Y] <;> repeat' first
      | exact le_add_of_nonneg_left (by positivity)
      | apply le_add_of_le_of_nonneg _ (by positivity)
  · rintro v (rfl | rfl) w (rfl | rfl) p <;> dsimp only [F, b, X, Y] <;> repeat' first
      | exact le_add_of_nonneg_left (by positivity)
      | apply le_add_of_le_of_nonneg _ (by positivity)

end SquarePacking.SquareCovering.Profile
