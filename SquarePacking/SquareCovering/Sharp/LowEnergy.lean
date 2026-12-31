module

public import SquarePacking.SquareCovering.Sharp.RatioScale
public import SquarePacking.SquareCovering.Sharp.SmoothMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Small tilts carry arbitrarily little of the straight-section energy -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

private theorem normalize_low {C A x E Δ a ε : ℝ}
    (pc : 0 < C) (pa : 0 < A) (h : 1 ≤ x) (large : x ^ 36 ≤ E)
    (eq : E = Δ * x ^ 72) (ha : 0 < a) (small : a ≤ 1)
    (floor : 32 / ε ≤ x) (pe : 0 < ε) (cut : C * (A ^ 2 + A) * a ≤ ε / 2) :
    (E * x ^ 48) ^ 2 * (2 * (1 / x ^ 36)) ^ 4 +
      C * ((A * E) ^ 2 * (a / x ^ 24) + (a / x ^ 24) ^ 2 * (A * E)) ≤
      ε * (Δ * (E * x ^ 48)) := by
  have px := zero_lt_one.trans_le h
  have le : 1 ≤ E := (one_le_pow₀ h).trans large
  have pos := zero_lt_one.trans_le le
  let U := E ^ 2 / x ^ 24
  have nu : 0 ≤ U := by unfold U; positivity
  have base : Δ * (E * x ^ 48) = U := by unfold U; rw [eq]; field_simp
  have bill : (E * x ^ 48) ^ 2 * (2 * (1 / x ^ 36)) ^ 4 = 16 / x ^ 24 * U := by
    unfold U; field_simp; norm_num
  have a₁ : (A * E) ^ 2 * (a / x ^ 24) = A ^ 2 * a * U := by unfold U; ring
  have a₂ : (a / x ^ 24) ^ 2 * (A * E) ≤ A * a * U := by
    have l := small.trans (one_le_mul_of_one_le_of_one_le le (one_le_pow₀ h (n := 24)))
    unfold U
    field_simp
    linarith only [l]
  have cmp : 16 / x ^ 24 ≤ ε / 2 := by
    have q := (div_le_iff₀ pe).mp (floor.trans (le_self_pow₀ h (by decide : (24 : ℕ) ≠ 0)))
    rw [div_le_iff₀ (by positivity)]
    linarith only [q]
  rw [base, bill, a₁]
  linarith only [mul_le_mul_of_nonneg_right cmp nu, mul_le_mul_of_nonneg_right cut nu,
    mul_le_mul_of_nonneg_left a₂ pc.le]

/-- The integral also charges every larger tilt at the threshold value.
The same η and N work for all caps, even if chosen separately for every board. -/
theorem low_energy {ε : ℝ} (pe : 0 < ε) :
    ∃ η > (0 : ℝ), ∃ N ≥ (1 : ℝ), ∀ {L : ℝ}, N ≤ L → 1 ≤ (⌈L⌉₊ - L) * L ^ (3 / 7 : ℝ) →
      ∀ {t : Fin (number ⊤ L) → UnitSquare}, Covers t (rect L L) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 →
      let d := 1 / inverseScale L ^ 48
      (∫ p, min ‖vector t L δ p‖ (η * d) ^ 2) ≤ ε * ((⌈L⌉₊ - L) * L) := by
  obtain ⟨C, pc, m⟩ := smooth_moments
  let A : ℝ := 3000000000000
  have pa : 0 < A := by norm_num [A]
  let a := min 1 (ε / 2 / (C * (A ^ 2 + A)))
  have ha : 0 < a := by unfold a; positivity
  have cut : C * (A ^ 2 + A) * a ≤ ε / 2 :=
    (le_div_iff₀' (by positivity)).mp (min_le_right ..)
  refine ⟨a ^ 2, by positivity, max (10 ^ 80) ((32 / ε) ^ 120),
    le_trans (by norm_num) (le_max_left ..), ?_⟩
  intro L big far t c δ hp hs d
  obtain ⟨large, size⟩ := max_le_iff.mp big
  have hl : 1 ≤ L := by linarith only [large]
  obtain ⟨px, scale, eq, side, lb, _⟩ := ratio_scale hl far
  let x := inverseScale L
  have h : 1 ≤ x := le_of_pow_le_pow_left₀ (by decide : 120 ≠ 0) px.le
    ((one_pow _).trans_le (hl.trans scale))
  have floor : 32 / ε ≤ x := le_of_pow_le_pow_left₀ (by decide : 120 ≠ 0) px.le (size.trans scale)
  have ep : 0 < profile L := lt_of_lt_of_le (by positivity) lb
  have le := lb.trans (le_mul_of_one_le_left ep.le (by norm_num [A] : 1 ≤ A))
  have start : 1 ≤ A * profile L * (1 / x ^ 36) := by
    rw [← mul_div_assoc, mul_one]; exact (one_le_div (by positivity)).mpr le
  have b := (m c (zero_le_one.trans hl) rfl hp hs (profile_upper large)
    (by positivity) start).2.2.2 (a / x ^ 24) (by positivity)
  have corr : a ^ 2 * d = (a / x ^ 24) ^ 2 := by change a ^ 2 * (1 / x ^ 48) = _; ring
  rw [corr]
  apply b.trans
  have norm := normalize_low pc pa h lb eq ha (min_le_left ..) floor pe cut
  rw [← side] at norm
  exact norm

end SquarePacking.SquareCovering.Sharp
