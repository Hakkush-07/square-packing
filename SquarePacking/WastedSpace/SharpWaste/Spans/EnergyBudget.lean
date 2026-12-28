module

public import SquarePacking.WastedSpace.SharpWaste.Spans.JointSlab
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The remaining jump integral on a selected span

Substitute the estimates for the original pair measure. Only the
large jump term still needs the return charge.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging Joint

def separateBudget (x p C d u t B ζ η σ ξ waste V : ℝ) (peak jump : ℝ≥0∞) :=
  let H := B / x ^ 6
  let size := ENNReal.ofReal (4 * σ / η ^ 2 * x ^ 24)
  let e := 1 / x ^ 6
  let area := (diskArea 200).toReal * waste
  energyBill x p C (d * e) (u * e) (t * e) H size
    (ENNReal.ofReal (1 / x ^ 7) * size + ENNReal.ofReal (1 + H) *
      ENNReal.ofReal (peak.toReal / 2 + 2 * ξ * area))
    jump (ENNReal.ofReal (18 * lineFactor * p * waste))
    (2 * ENNReal.ofReal (1 + 4 * H) * ENNReal.ofReal (ζ * waste / e ^ 2))
    (ENNReal.ofReal (1 + H) * ENNReal.ofReal ((2 * x ^ 2 + 2) * V * area))

def pathBudget (x p C d t B ζ η σ ξ waste V : ℝ) :=
  separateBudget x p C d d t B ζ η σ ξ waste V

theorem energy_budget {B m t ζ x : ℝ} (good : JointSlab B m t ζ x)
    {n : ℕ} {L s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {j : Bool} {p y a b T η ε σ : ℝ} {u g w cost : ℝ → ℝ} {S G : Set ℝ}
    (c : ComparisonLine (f j) u g w cost S G x y a b T η ε σ p (B / x ^ 6))
    (right : Bool) (flat : FlatPaths (f j) G y p m (t / 3)) (nt : 0 ≤ t)
    (cut : 1 / x ^ 2 ≤ δ) (sg : γ ≤ 1 / 10) (nf : 0 ≤ ξ)
    {C d : ℝ} (pd : 0 < d) (step : p * ((b / 2 + ε) / x ^ 12) ≤ C)
    (sc : C ≤ 1 / 4) (se : phaseFee x (B / x ^ 6) ≤ 1 / 2)
    (start : s ≤ -10) (stop : L + 10 ≤ r)
    {R : Index f → Work} {V F V' F' : ℝ}
    (adj : ∀ i, Adjusted (windows f i) (R i)) (approx : Approximations f R V F V' F')
    (work : ∃ η κ, ∀ i, ∃ B H, (windows f i).Ready (R i) ρ η κ B H)
    (low : ∀ i, ((f j).large i).clipped (R ⟨j, .inl i⟩) y ≤ 1 / x ^ 7) :
    let peak := peakOn (windows f) R (long f) (x ^ 2) (1 / x ^ 7)
      (across (axis j)) (min y (remote L right)) (max y (remote L right))
    peak ≠ ∞ →
    ENNReal.ofReal p * ENNReal.ofReal (2 * (1 - a) - 5 * σ) ≤
      pathBudget x p C d t B ζ η σ ξ P.waste V peak
        (pathMass (f j) G u y p right (jumpPart (t * (1 / x ^ 6)))) := by
  intro peak fin
  have px : 0 < x := by linarith [c.large]
  have pw : 0 < x ^ 2 := by positivity
  have pm : 0 ≤ 1 / x ^ 7 := by positivity
  obtain ⟨bound,profile⟩ := weighted_peaks f R j c right pw pm sg nf fin low
  obtain ⟨η',κ,ready⟩ := work
  have err := partner_error (R := fun i => R ⟨j, .inl i⟩) (η' := η') (κ := κ)
    c right pw start stop (fun i => adj ⟨j, .inl i⟩) (fun i => ready ⟨j, .inl i⟩)
  have phase := c.energy (D' := d * (1 / x ^ 6)) (t := t * (1 / x ^ 6)) right
    (by positivity) (by positivity) pm step sc se profile
  exact phase.trans (energyBill_mono ((measure_mono c.paths.subset).trans c.line.size)
    bound le_rfl (c.pair_difference right) (good.pair c right flat nt cut)
    (err.trans (mul_le_mul_right (approx j).1 _)))

end SquarePacking.WastedSpace.SharpWaste.Spans
