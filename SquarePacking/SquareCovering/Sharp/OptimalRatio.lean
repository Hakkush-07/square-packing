module

public import SquarePacking.SquareCovering.Sharp.RatioScale
public import SquarePacking.SquareCovering.Sharp.StraightRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two-sided phase ratio on almost all straight columns of an optimal cover -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

/-- Quantitative (2.3) on the entire last range of the profile, including its
lower endpoint. At any fixed upper tilt factor T the error, fractional width
and fractional height can be made simultaneously smaller than ε. -/
theorem optimal_ratio {α T ε : ℝ} (ha : 0 < α) (ha' : α ≤ 1 / 4) (pe : 0 < ε) :
    ∃ N ≥ (1 : ℝ), ∀ {L : ℝ}, N ≤ L → 1 ≤ (⌈L⌉₊ - L) * L ^ (3 / 7 : ℝ) →
      ∀ {t : Fin (number ⊤ L) → UnitSquare}, Covers t (rect L L) →
      let x := inverseScale L
      let d := 1 / x ^ 48
      let R := profile L * x ^ 24
      let F := physicalPhase t L .horizontal
      ∀ {δ u : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → (T + α) * d ≤ δ / 2 → |u| ≤ 1 / d →
      ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (ε * L) ∧
        ∀ a ∈ Icc 0 L, a ∉ U →
        ∃ V : Set ℝ, MeasurableSet V ∧ volume V ≤ ENNReal.ofReal (ε * R) ∧
          ∀ y ∈ Icc 0 L, y ∉ V →
          ‖vector t L δ (a, y)‖ ∈ Icc (3 * α * d) (T * d) →
          ‖F (a, y)‖ = 1 ∧ ∀ h ∈ ({u, -u} : Set ℝ),
            ‖F (a, y + h) / F (a, y) - gridPhase (-h * (vector t L δ (a, y)).re)‖ ≤ ε := by
  let A : ℝ := 3000000000000
  have pa : 0 < A := by norm_num [A]
  have la : 1 ≤ A := by norm_num [A]
  obtain ⟨C, pc, X, x2, estimate⟩ := straight_ratio pa ha ha'
  let Y := max X (max (C * A / ε) (max (2 * A / ε) ((1 + 2 * Real.pi * T ^ 2) / ε)))
  refine ⟨max (10 ^ 80) (Y ^ 120), le_trans (by norm_num) (le_max_left ..), ?_⟩
  intro L large far t c x d R F δ u hp hs room hu
  obtain ⟨huge, big⟩ := max_le_iff.mp large
  have hl : 1 ≤ L := by linarith only [huge]
  obtain ⟨px, scale, _, side, lb, ub⟩ := ratio_scale hl far
  change Y ^ 120 ≤ L at big
  have yx : Y ≤ x := le_of_pow_le_pow_left₀ (by decide : 120 ≠ 0) px.le (big.trans scale)
  obtain ⟨start, rest⟩ := max_le_iff.mp yx
  obtain ⟨width, more⟩ := max_le_iff.mp rest
  obtain ⟨height, err⟩ := max_le_iff.mp more
  have ep : 0 < profile L := lt_of_lt_of_le (by positivity) lb
  have up := le_mul_of_one_le_left ep.le la
  have sz : L ≤ A * profile L * x ^ 48 :=
    side.trans_le (mul_le_mul_of_nonneg_right up (by positivity))
  have shift : |u| ≤ x ^ 48 := by simpa [d, one_div] using hu
  obtain ⟨U, mu, su, good⟩ := estimate c (zero_le_one.trans hl) rfl start
    (profile_upper huge) (lb.trans up) (mul_le_mul_of_nonneg_left ub pa.le) sz hp hs shift
  refine ⟨U, mu, su.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · apply le_trans (b := C * A * (profile L * x ^ 47)) (le_of_eq (by ring))
    apply (mul_le_mul_of_nonneg_right ((div_le_iff₀ pe).mp width) (by positivity)).trans_eq
    exact Eq.trans (b := ε * (profile L * x ^ 48)) (by ring) (congrArg (ε * ·) side.symm)
  intro a hit out
  obtain ⟨V, mv, sv, cmp⟩ := good a hit out
  refine ⟨V, mv, sv.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · apply le_trans (b := 2 * A * (profile L * x ^ 23)) (le_of_eq (by ring))
    apply (mul_le_mul_of_nonneg_right ((div_le_iff₀ pe).mp height) (by positivity)).trans_eq
    unfold R
    ring
  intro y hy keep band
  obtain ⟨norm, bound⟩ := cmp y hy keep room band
  refine ⟨norm, fun h hh => (bound h hh).trans ?_⟩
  have le : d ≤ 1 / x := one_div_le_one_div_of_le px
    (le_self_pow₀ (by linarith : 1 ≤ x) (by decide))
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left le (by positivity))).trans
  rw [← mul_div_assoc, mul_one, ← add_div, div_le_iff₀ px, mul_comm ε]
  exact (div_le_iff₀ pe).mp err

end SquarePacking.SquareCovering.Sharp
