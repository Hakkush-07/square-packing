module

public import SquarePacking.WastedSpace.SharpWaste.Gap.LongBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From the explicit difference to localization of a long field
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

open Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool} {p q y l u B H τ w z : ℝ}
variable {a b η ε σ e S : ℝ} {positive : Bool}

/-- An explicit lower bound on the physical difference. The three
factors are transition height, displacement with both time errors,
and width with the interval and short-span exclusions. -/
def longFloor (p q x w S η ε : ℝ) :=
  ENNReal.ofReal (p - 2 * (q * (1 / x ^ 6))) *
    ENNReal.ofReal ((4 - 4 * ε) * w) * ENNReal.ofReal ((S - 20 * η - 2 * ε) * x ^ 24)

theorem RunBand.long_bound
    (band : RunBand f R j p q y l u (B * x ^ 12) (η * x ^ 24) (τ * x ^ 12))
    (sec : ClockSection P δ p x a b σ B w e positive (axis j) y l u)
    (width : MeshWidths P δ p y l u w (η * x ^ 24) (axis j))
    (budget : RunBudget f R p q (2 * (1 - b) / a ^ 2) σ η)
    (hl : 0 ≤ L) (hp : 0 < δ) (cap : δ ≤ slopeCutoffAngle) (px : 0 < x)
    (nq : 0 ≤ q) (sep : 2 * (q * (1 / x ^ 6)) < p) (nh : 0 ≤ η)
    (step : w ∈ Ioc 0 (x ^ 12)) (big : 1 ≤ B) (nt : 0 ≤ τ)
    (pe : 0 < ε) (small : ε ≤ 1) (se : σ ≤ ε)
    (st : τ * x ^ 12 ≤ ε * w) (wall : 4 ≤ ε * w)
    (flux : (∫⁻ t, lineFlux ((axis j).sectionVelocity (capVelocity P.pinwheelCompletion δ)) t)
      ≤ ENNReal.ofReal (ε * x ^ 24)) :
    longFloor p q x w (2 * (1 - b) / a ^ 2) η ε ≤ longDifference f R j p q w := by
  obtain ⟨hy,_,⟨_,_,_,_,_,len,_⟩,_⟩ := sec
  have time := st.trans (mul_le_of_le_one_left step.1.le small)
  have buf := step.2.trans (le_mul_of_one_le_left (pow_nonneg px.le 12) big)
  apply le_trans _ (band.long_difference budget.2.2.2.1 budget.1 hl hp cap px nq sep
    ⟨by linarith [hy.1],by linarith [hy.2]⟩ step.1 buf (by positivity) (by positivity)
    time width (by positivity) flux)
  have len' : 2 * (1 - b) / a ^ 2 - ε ≤ (u - l) / x ^ 24 :=
    by linarith only [(abs_le.mp len).1,se]
  exact mul_le_mul' (mul_le_mul_right (ENNReal.ofReal_le_ofReal (by linarith only [st,wall])) _)
    (ENNReal.ofReal_le_ofReal (by linarith only [(le_div_iff₀ (by positivity)).mp len']))

/-- A region of small integrated deviation from any constant has small
long variation. The error is the explicit difference between the upper
and lower estimates for a single displacement. -/
theorem FieldControl.long_local (fields : FieldControl f R j p q S η)
    (pw : 0 < w) (lower : longFloor p q x w S η ε ≤ longDifference f R j p q w) :
    let b := q * (1 / x ^ 6)
    let G := longField f R j p b (1 / x ^ 7)
    let U := ENNReal.ofReal (1 + 1 / x ^ 5) *
      ENNReal.ofReal ((4 * (S * x ^ 24) + η * x ^ 24) * (p - 2 * b))
    ∃ ν : Measure Point, ν univ ≤ U ∧ Localizes (axis j) (f j).flow G ν (p - 2 * b) ∧
      ∀ A : Set Point, MeasurableSet A → ∀ base : ℝ,
        ENNReal.ofReal w * ν A ≤
          2 * (∫⁻ z in Metric.cthickening w A, ENNReal.ofReal |G z - base|) +
          (ENNReal.ofReal w * U - longFloor p q x w S η ε) := by
  intro b G U
  obtain ⟨ν,_,size,_,loc,_⟩ := fields
  refine ⟨ν,size,loc,?_⟩
  have test := (loc.2.2 w).2
  rw [abs_of_pos pw] at test
  apply test
  apply (mul_le_mul_right size (ENNReal.ofReal w)).trans
  apply le_trans (le_add_tsub ..)
  exact add_le_add lower le_rfl

end SquarePacking.WastedSpace.SharpWaste.Gap
