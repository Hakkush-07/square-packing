module

public import SquarePacking.WastedSpace.SharpWaste.ThreeAngles.PathTests
public import SquarePacking.WastedSpace.SharpWaste.Spans.EnergyBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both energy estimates before normalization

The raw-angle term uses the same path marginal as the long profile.
It can be absorbed by enlarging the long error constant.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.ThreeAngles

open Spans Charging Spans.Joint

private theorem error_sum {H x V a : ℝ} (nh : 0 ≤ H) (nv : 0 ≤ V) (na : 0 ≤ a) :
    ENNReal.ofReal (1 + 4 * H) * ENNReal.ofReal (rawFactor * a) +
      ENNReal.ofReal (1 + H) * ENNReal.ofReal ((2 * x ^ 2 + 2) * V * a) ≤
    ENNReal.ofReal (1 + H) * ENNReal.ofReal ((2 * x ^ 2 + 2) * (V + 2 * rawFactor) * a) := by
  have pc := rawFactor_pos
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h : 1 + 4 * H ≤ (1 + H) * (2 * x ^ 2 + 2) * 2 := by
    nlinarith [mul_nonneg nh (sq_nonneg x)]
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg pc.le na)]

theorem separate_budget {B m t ζ x : ℝ} (good : JointSlab B m t ζ x)
    {n : ℕ} {L s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {j : Bool} {p y a b T η ε σ : ℝ} {u g w cost : ℝ → ℝ} {S G : Set ℝ}
    (c : ComparisonLine (f j) u g w cost S G x y a b T η ε σ p (B / x ^ 6))
    (right first : Bool) (flat : FlatPaths (f j) G y p m (t / 3)) (nt : 0 ≤ t)
    (cut : 1 / x ^ 2 ≤ δ) (sg : γ ≤ 1 / 10) (nf : 0 ≤ ξ)
    {C d V₀ : ℝ} (pd : 0 < d) (pv : 0 ≤ V₀)
    (single : SingleHigh P.pinwheelCompletion δ (t * (1 / x ^ 6)) (d * (1 / x ^ 6)))
    (step : p * ((b / 2 + ε) / x ^ 12) ≤ C)
    (sc : C ≤ 1 / 4) (se : phaseFee x (B / x ^ 6) ≤ 1 / 2)
    (start : s ≤ -10) (stop : L + 10 ≤ r)
    {R : Index f → Work} {F V' F' : ℝ}
    (adj : ∀ i, Adjusted (windows f i) (R i)) (approx : Approximations f R V₀ F V' F')
    (work : ∃ η κ, ∀ i, ∃ B H, (windows f i).Ready (R i) ρ η κ B H)
    (low : ∀ i, ((f j).large i).clipped (R ⟨j, .inl i⟩) y ≤ 1 / x ^ 7) :
    let peak := peakOn (windows f) R (long f) (x ^ 2) (1 / x ^ 7)
      (across (axis j)) (min y (remote L right)) (max y (remote L right))
    peak ≠ ∞ →
    ENNReal.ofReal p * ENNReal.ofReal (2 * (1 - a) - 5 * σ) ≤
      separateBudget x p C d (jumpRate first d) t B ζ η σ ξ P.waste
        (V₀ + 2 * rawFactor) (keep first peak)
        (pathMass (f j) G u y p right (jumpPart (t * (1 / x ^ 6)))) := by
  intro peak fin
  have px : 0 < x := by linarith [c.large]
  have pw : 0 < x ^ 2 := by positivity
  have pm : 0 ≤ 1 / x ^ 7 := by positivity
  obtain ⟨bound,profile⟩ := weighted_peaks f R j c right pw pm sg nf fin low
  obtain ⟨η',κ,ready⟩ := work
  have err := partner_error (R := fun i => R ⟨j, .inl i⟩) (η' := η') (κ := κ)
    c right pw start stop (fun i => adj ⟨j, .inl i⟩) (fun i => ready ⟨j, .inl i⟩)
  have hl := c.inner.1.trans c.inner.2
  let dir := across (axis j)
  let q := fun z => rawFactor * wasteAt P.pinwheelCompletion (dir.physical z)
  have mq : Measurable q := measurable_const.mul
    ((measurable_wasteAt _).comp dir.physical.continuous.measurable)
  have hs : δ ≤ Real.pi / 8 := c.small.trans (by unfold slopeCutoffAngle; linarith [Real.pi_pos])
  have typ := (Classical.choose_spec raw_error).2 _ (P.pinwheelCompletion_disjoint hl hl)
    c.pos hs (by positivity) single
  have phase := path_tests c right first (D' := d * (1 / x ^ 6)) (t := t * (1 / x ^ 6))
    (by positivity) (by positivity) pm step sc se
    profile mq (fun z => by
      obtain ⟨θ,_,data⟩ := typ (dir.physical z)
      exact ⟨θ,data⟩)
  rw [show jumpRate first (d * (1 / x ^ 6)) = jumpRate first d * (1 / x ^ 6) by
    cases first <;> simp [jumpRate,mul_assoc]] at phase
  apply phase.trans
  refine energyBill_mono ((measure_mono c.paths.subset).trans c.line.size) ?_ le_rfl
    (c.pair_difference right) (good.pair c right flat nt cut) ?_
  · cases first
    · exact zero_le
    exact bound
  exact (add_le_add (mul_le_mul_right (area_error P hl rawFactor_pos dir) _)
    (err.trans (mul_le_mul_right (approx j).1 _))).trans
      (error_sum c.peak pv (mul_nonneg ENNReal.toReal_nonneg (P.waste_nonneg hl hl)))

end SquarePacking.WastedSpace.SharpWaste.ThreeAngles
