module

public import SquarePacking.SquareCovering.Sharp.Area
public import SquarePacking.SquareCovering.Sharp.Columns
public import SquarePacking.SquareCovering.Profile.Finish
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The sharp cost of a run of full blocks -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Sharp

open Construction Profile

variable {a : Timing} {s v : State a} {u : ℝ} {b : ℕ}

def target (s : State a) (u : ℝ) :=
  area (width s) s.T s.q a.z + (2 + 10000000 * u⁻¹) * a.t * s.T + 5000000 * u ^ 6

theorem terminal (h : Scale a u) (r : Ready s u) (stop : a.t ^ 2 * s.T ≤ 40) :
    Build univ (target s u) (tail (width s) s.T a.z s.q) := by
  obtain ⟨w0,w1⟩ := r.bounds h
  have ht := a.pos
  have hu := h.up
  have tp := s.tp
  have cap := (finish h.large_sq h.tilt_sq).cap s.sizes.1 s.sizes.2.1 w0
    (by linarith only [w1] : width s ≤ s.N + 4) s.top stop s.lo
    (le_refl (0 : ℝ)) (by linarith only [s.small, ht]) (le_refl 0) (Nat.cast_nonneg s.N)
  refine cap.mono ?_ ?_
  · unfold wedge target area
    have pw : 0 ≤ width s := by linarith only [w0,s.sizes.2.2]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pw w1 2) s.qp.le,
      show 0 ≤ (2 + 10000000 * u⁻¹) * a.t * s.T by positivity]
  · simp [tip, tail]

theorem Step.pay (e : Step s v b) (h : Scale a u) (r : Ready s u) :
    s.rows * (s.N : ℝ) +
      (b * (s.T - (s.rows - s.q)) - v.q * (b : ℝ) ^ 2 / 2 + 3000000 * u ^ 3) +
      target v u ≤ target s u := by
  have ht := a.pos
  have hu := h.up
  have step : u ^ 3 ≤ 2 * u⁻¹ * a.t * (s.T - v.T) := by
    apply le_of_mul_le_mul_left _ (mul_pos ht hu)
    linarith only [h.tilt, congrArg (· * (a.t ^ 2 * (s.T - v.T))) h.inv,
      congrArg (· * (s.T - v.T)) h.wall, e.progress]
  have offset : (2 + 1000 * u⁻¹) * a.t * s.rows ≤
      (2 + 1000 * u⁻¹) * a.t * (s.T - v.T) + 3 := by
    have le : (s.rows : ℝ) ≤ s.T - v.T + 1 := by
      linarith only [e.time, s.small, a.small, mul_nonneg v.qp.le (Nat.cast_nonneg b)]
    linarith only [mul_le_mul_of_nonneg_left le
      (show 0 ≤ (2 + 1000 * u⁻¹) * a.t by positivity),
      mul_le_mul_of_nonneg_right h.small ht.le, a.small]
  unfold target
  linarith only [e.charge h r, step, offset, one_le_pow₀ (n := 3) h.one]

theorem run (h : Scale a u) (r : Ready s u) :
    Build univ (target s u) (tail (width s) s.T a.z s.q) := by
  suffices ∀ j : ℕ, s.T ≤ j →
      Build univ (target s u) (tail (width s) s.T a.z s.q) from this _ (Nat.le_ceil _)
  intro j
  induction j generalizing s with
  | zero =>
    intro le
    exact (s.tp.not_ge (by simpa using le)).elim
  | succ j ih =>
    intro le
    rcases le_or_gt (a.t ^ 2 * s.T) 40 with stop | long
    · exact terminal h r stop
    obtain ⟨v,b,e⟩ := advance h s long
    have progress : 1 ≤ s.T - v.T := by
      apply le_of_mul_le_mul_left _ a.zp
      linarith only [e.progress, a.zt, a.small]
    have lt : v.T ≤ j := by
      push_cast at le
      linarith only [le,progress]
    let F := (s.rows : ℝ) - s.q
    have col := h.columns (T := s.T - F) e.pos v.qp v.small (e.retired_count h r) (by
      rw [show s.T - F - v.q * b = v.T by unfold F; linarith only [e.time]]
      exact v.top)
    have cap := (ih (e.ready h r) lt).move b (F + v.q * b)
    refine (((r.block h).build.union (col.move 0 F)).union cap).mono (e.pay h r) ?_
    intro x y hx
    rcases le_total y (F + v.q * x) with before | after
    · exact Or.inl (Or.inl (e.hit h r hx before))
    rcases le_total x (b : ℝ) with left | right
    · left; right
      simp only [retired, sub_zero]
      exact ⟨hx.1, left, by linarith only [after], by linarith only [hx.2.2.1]⟩
    right
    unfold tail F
    unfold F at after
    exact ⟨sub_nonneg.mpr right, by linarith only [e.move, hx.2.1],
      by linarith only [e.time, hx.2.2.1], by linarith only [after]⟩

end SquarePacking.SquareCovering.Sharp
