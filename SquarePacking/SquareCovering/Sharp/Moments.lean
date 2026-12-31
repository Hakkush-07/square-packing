module

public import SquarePacking.SquareCovering.Sharp.HighMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two estimates for small tilts at independent cutoffs -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s r H R S B : ℝ}
  {d : TransportDirection} {v : Point → ℝ} {F : TransverseFlow v s} {D : ℝ → ℝ}

def truncated (s : ℝ) (f : Point → ℝ) (p : Point) := min (f p) (s ^ 2) ^ 2

theorem truncated_integrable {f : Point → ℝ} (mf : Measurable f) (nf : ∀ p, 0 ≤ f p)
    (fi : Integrable f) (s : ℝ) : Integrable (truncated s f) := by
  apply (fi.const_mul (s ^ 2)).mono'
    (((mf.min measurable_const).pow_const 2).aestronglyMeasurable)
  refine ae_of_all _ fun p => ?_
  change ‖truncated s f p‖ ≤ s ^ 2 * f p
  rw [truncated, Real.norm_of_nonneg (sq_nonneg _), sq (min _ _)]
  exact mul_le_mul (min_le_right ..) (min_le_left ..) (le_min (nf _) (sq_nonneg _)) (sq_nonneg _)

private theorem low_step (hl : 0 ≤ L) (t : Fin n → UnitSquare) (s : ℝ) :
    (∫ p, truncated s (ownerTilt t L) p) ≤ (∫ p, truncated (s / 2) (ownerTilt t L) p) +
      s ^ 2 * (∫ p, above t L (s / 2) p) := by
  have it := truncated_integrable (owner_measurable t L) (owner_nonneg t L) (owner_integrable t hl)
  rw [← integral_const_mul, ← integral_add (it _) ((above_integrable t hl _).const_mul _)]
  apply integral_mono (it s) ((it _).add ((above_integrable t hl _).const_mul _))
  intro p
  change truncated s (ownerTilt t L) p ≤
    truncated (s / 2) (ownerTilt t L) p + s ^ 2 * above t L (s / 2) p
  have nn := owner_nonneg t L p
  by_cases big : (s / 2) ^ 2 ≤ ownerTilt t L p
  · have eq : above t L (s / 2) p = ownerTilt t L p := indicator_of_mem big _
    rw [eq, truncated, truncated, sq (min _ (s ^ 2))]
    exact (mul_le_mul (min_le_right ..) (min_le_left ..) (le_min nn (sq_nonneg _))
      (sq_nonneg _)).trans (le_add_of_nonneg_left (sq_nonneg _))
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (sq_nonneg _) (above_nonneg ..))
    rw [truncated, truncated, min_eq_left (le_of_not_ge big)]
    exact pow_le_pow_left₀ (le_min nn (sq_nonneg _)) (min_le_left ..) 2

/-- Finite-scale (2.2) for the owner. The energy estimate also counts larger
angles at the capped value. The truncation s² need not be above the floor b². -/
theorem owner_moments :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L b W : ℝ},
      Covers t (rect L L) → 0 ≤ L → n = number ⊤ L →
      (n - L ^ 2 : ℝ) ≤ W → 0 < b → 1 ≤ W * b →
      (∫ p, ownerTilt t L p) ≤ L ^ 2 * b ^ 2 + C * W ^ 2 / b ∧
      ∀ s > 0, (∫ p, truncated s (ownerTilt t L) p) ≤
        L ^ 2 * (2 * b) ^ 4 + 4 * C * W ^ 2 * s := by
  obtain ⟨C, pc, high⟩ := high_moment
  refine ⟨C, pc, ?_⟩
  intro n t L b W c hl opt ew pb large
  have nw : 0 ≤ W := le_trans (sub_nonneg.mpr (by simpa [sq] using c.area_le_card hl hl)) ew
  have fi := owner_integrable t hl
  constructor
  · obtain ⟨ii, eq⟩ := shelf_integral hl (b ^ 2)
    apply le_trans _ (add_le_add eq.le (high c hl opt ew pb large))
    rw [← integral_add ii (above_integrable t hl b)]
    apply integral_mono fi (ii.add (above_integrable t hl b))
    intro p
    rw [Pi.add_apply, shelf]
    by_cases hit : p ∈ rect L L
    · rw [indicator_of_mem hit]
      by_cases big : b ^ 2 ≤ ownerTilt t L p
      · rw [show above t L b p = ownerTilt t L p from indicator_of_mem big _]
        exact le_add_of_nonneg_left (sq_nonneg _)
      exact (le_of_not_ge big).trans (le_add_of_nonneg_right (above_nonneg ..))
    rw [owner_off hit, indicator_of_notMem hit, zero_add]
    exact above_nonneg ..
  intro s ps
  have base (x : ℝ) (px : 0 < x) (hx : x ≤ 2 * b) :
      (∫ p, truncated x (ownerTilt t L) p) ≤ L ^ 2 * (2 * b) ^ 4 + 4 * C * W ^ 2 * x := by
    obtain ⟨ii, eq⟩ := shelf_integral hl ((2 * b) ^ 4)
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [← eq]
    apply integral_mono (truncated_integrable (owner_measurable t L) (owner_nonneg t L) fi _) ii
    intro p
    rw [truncated, shelf]
    by_cases hit : p ∈ rect L L
    · rw [indicator_of_mem hit]
      apply (pow_le_pow_left₀ (le_min (owner_nonneg ..) (sq_nonneg _))
        (min_le_right (ownerTilt t L p) (x ^ 2)) 2).trans
      rw [← pow_mul]
      exact pow_le_pow_left₀ px.le hx 4
    rw [owner_off hit, min_eq_left (sq_nonneg _), indicator_of_notMem hit]
    norm_num
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (s / (2 * b)) (by norm_num : (1 : ℝ) < 2)
  have reach := (div_lt_iff₀ (by positivity : 0 < 2 * b)).mp hm
  clear hm
  induction m generalizing s with
  | zero => exact base s ps (by simpa using reach.le)
  | succ m ih =>
    by_cases small : s ≤ 2 * b
    · exact base s ps small
    have next := ih (s := s / 2) (by positivity) (by rw [pow_succ] at reach; linarith)
    have big := large.trans (mul_le_mul_of_nonneg_left (show b ≤ s / 2 by linarith) nw)
    apply (low_step hl t s).trans
    apply (add_le_add next (mul_le_mul_of_nonneg_left
      (high c hl opt ew (half_pos ps) big) (sq_nonneg s))).trans_eq
    field_simp
    ring

end SquarePacking.SquareCovering.Sharp
