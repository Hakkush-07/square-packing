module

public import SquarePacking.Deficiency.WallSequence.Boundary
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # All limiting profiles obey the caps in both orders -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open WastedSpace.SharpWaste
open Filter Spans WallAllocation LocalEstimates Sampling
open WallEndpoints (left right)

variable {c A T K : ℝ} {p : ℕ → Board c} {i : Fin 4} {l b : ℝ≥0∞} {h : ℕ → ℝ≥0∞}
    {m n t : ℕ} {u v : Fin m → Option (Fin n)}

private theorem scales (M : ℝ) :
    Tendsto (fun E : ℝ => E ^ (-5 / 6 : ℝ) / (E ^ (-1 / 3 : ℝ)) ^ 2) atTop (𝓝 0) ∧
    ∀ᶠ E : ℝ in atTop, E ^ (-5 / 6 : ℝ) + (E ^ (-1 / 3 : ℝ)) ^ 2 * M < E ^ (-1 / 2 : ℝ) := by
  have t : Tendsto (fun E : ℝ => E ^ (-1 / 6 : ℝ)) atTop (𝓝 0) := by
    rw [neg_div]
    exact tendsto_rpow_neg_atTop (by norm_num)
  have sum := small_power.add (t.mul_const M)
  rw [zero_mul, add_zero] at sum
  constructor
  · apply t.congr'
    filter_upwards [eventually_gt_atTop 0] with E pe
    rw [← Real.rpow_mul_natCast pe.le, ← Real.rpow_sub pe]
    norm_num
  · filter_upwards [eventually_gt_atTop 0, sum.eventually (gt_mem_nhds zero_lt_one)]
      with E pe small
    rw [← div_lt_one (by positivity : 0 < E ^ (-1 / 2 : ℝ)), add_div, mul_div_right_comm,
      ← Real.rpow_mul_natCast pe.le, ← Real.rpow_sub pe, ← Real.rpow_sub pe]
    norm_num at small ⊢
    exact small

namespace Stable.Fits

variable {s : Stable p i A T K t u v} {w : Fin t × ℝ → Fin n → ℝ}

/-- A cap bound valid along the sample passes to every local limit
at interior heights. Both thresholds may tend to zero. -/
theorem bound (f : Limits p i l b h) (pc : 0 < c) (a : Fin t) (x : Fin n)
    {M y : ℝ} (nm : 0 ≤ M) (hy : y ∈ Ioo (0 : ℝ) 1)
    (cap : ∀ j, (p j).level i ((s.labels j).x x) ≤ M)
    (approx : ∀ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∀ᶠ j in atTop, ∀ z, |z - y| ≤ r →
        |s.slope j a x z - w (a, y) x| ≤ ε) : |w (a, y) x| ≤ M := by
  have grow := f.scale_limit pc
  obtain ⟨tiny, small⟩ := scales M
  refine cap_limit (a := fun j => s.base j a) (f := fun j => s.trace j x)
    hy (Eventually.of_forall fun j => (p j).radius_pos)
    (Eventually.of_forall fun j => (p j).d_pos) (tiny.comp grow) approx ?_
  intro ε pe
  filter_upwards [f.small pe, grow.eventually small, f.mid.eventually (gt_mem_nhds
    (lt_top_iff_ne_top.mpr f.finiteMid))] with j size cut finite
  refine (s.cap_excess a j x finite.ne nm (cap j) cut).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc ε]
  exact mul_le_mul_of_nonneg_right size (mul_pos (p j).d_pos (p j).radius_pos).le

theorem capped (fit : s.Fits w) (f : Limits p i l b h) (pc : 0 < c) (pa : 0 < A) :
    ∀ᵐ z ∂stripMeasure t, Capped m A (extend u) (w z) ∧ Capped m A (extend v) (w z) := by
  have good : ∀ᵐ y : ℝ, ∀ a : Fin t,
      Capped m A (extend u) (w (a, y)) ∧ Capped m A (extend v) (w (a, y)) := by
    have away (a : ℝ) : ∀ᵐ y : ℝ, y ≠ a := by simp [ae_iff]
    filter_upwards [fit.approx, away 0, away 1] with y approx hz ho
    intro a
    have cap (j : ℕ) (hj : j < m) (x : Fin n)
        (hit : extend u j = some x ∨ extend v j = some x) :
        |w (a, y) x| ≤ (j + 1 : ℝ) * (A / (m + 1 : ℝ)) := by
      by_cases hy : y ∈ Icc (0 : ℝ) 1
      · have inside : y ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hy.1 (Ne.symm hz),
          lt_of_le_of_ne hy.2 ho⟩
        exact bound (s := s) f pc a x (by positivity) inside
          (fun k => (s.labels k).cap hj hit) (approx hy a x)
      · rw [fit.outside _ hy, abs_zero]
        positivity
    constructor
    · intro j hj
      cases e : extend u j with
      | none => rw [value, abs_zero]; positivity
      | some x => exact cap j hj x (.inl e)
    · intro j hj
      cases e : extend v j with
      | none => rw [value, abs_zero]; positivity
      | some x => exact cap j hj x (.inr e)
  exact (Measure.quasiMeasurePreserving_snd.ae good).mono fun z hz => hz z.1

end Stable.Fits

end SquarePacking.Deficiency.WallSequence
