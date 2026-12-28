module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceWaste
public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceLock
public import SquarePacking.WastedSpace.SharpWaste.Gap.ReturnRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One set of tolerances for high occupancy and the affine trace -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work}
    {p q S σ η : ℝ}

namespace TraceGrid

/-- Inputs common to every trace on a sample. The bound on the
exceptional area allows any step up to x¹² and any smaller history. -/
def ReturnTests (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z) (R : Index f → Work)
    (p q S σ y β D' b err width : ℝ) (U : Set ℝ) :=
  let C := 144 * S + 1
  let W := C * x ^ 24
  ∃ M₀ e₀ κ α₀ ν B₀ : ℝ, 40 ≤ D' ∧ 0 < M₀ ∧ 0 < e₀ ∧ 0 < κ ∧ κ ≤ 1 / 32 ∧
    α₀ ≤ 2 * κ ^ 4 ∧ halfHeight β ≤ M₀ / e₀ ∧ M₀ / e₀ ≤ D' / 4 ∧
    Readings f R p q σ y M₀ e₀ α₀ U ∧ 0 < ν ∧ ν ≤ κ ∧ 0 ≤ B₀ ∧
    WasteControl f R p q S σ D' W (ν ^ 3 * (D' * W) / 14) B₀ ∧
    (∀ t ≤ x ^ 12, ∀ history ≤ ENNReal.ofReal (err * x ^ 36),
      ENNReal.ofReal (7 * W * (width + x ^ 11)) +
        (history + ENNReal.ofReal (2 * (t + 2 * x ^ 11)) *
          (∫⁻ u, lineFlux (returnVelocity P δ) u)) ≤ ENNReal.ofReal (ν ^ 3 * (D' * W) / 28)) ∧
    13 * rise D' β ≤ ν ^ 3 * D' / 28 ∧
    686 * B₀ ≤ lineThreshold β * (κ ^ 3 * W) ∧
    810000 * κ * W + traceConstant * (7 * P.waste) ≤ b ^ 3 * x ^ 24 ∧
    16 * π * C ≤ b * x ^ 2

theorem trace_area {Z₀ ω err d ν t : ℝ} {hist flux : ℝ≥0∞}
    (hx : 1 ≤ x) (pz : 0 < Z₀) (po : 0 < ω) (large : 1 / ω ≤ x)
    (fee : (14 * Z₀ + 7) * ω ≤ ν ^ 3 * (d * Z₀) / 28)
    (ne : err ≤ ω) (step : t ≤ x ^ 12) (base : hist ≤ ENNReal.ofReal (err * x ^ 36))
    (flow : flux ≤ ENNReal.ofReal (ω * x ^ 24)) :
    ENNReal.ofReal (7 * (Z₀ * x ^ 24) * (ω * x ^ 12 + x ^ 11)) +
      (hist + ENNReal.ofReal (2 * (t + 2 * x ^ 11)) * flux) ≤
        ENNReal.ofReal (ν ^ 3 * (d * x ^ 12 * (Z₀ * x ^ 24)) / 28) := by
  have px := zero_lt_one.trans_le hx
  have one : x ^ 11 ≤ ω * x ^ 12 := by
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀' po).mp large) (pow_nonneg px.le 11)]
  have travel : 2 * (t + 2 * x ^ 11) ≤ 6 * x ^ 12 := by
    linarith only [step,pow_le_pow_right₀ hx (by decide : 11 ≤ 12)]
  have base' := base.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right ne (pow_nonneg px.le 36)))
  apply le_trans (add_le_add le_rfl (add_le_add base'
    (mul_le_mul' (ENNReal.ofReal_le_ofReal travel) flow)))
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith only [mul_le_mul_of_nonneg_right fee (pow_nonneg px.le 36),
    mul_le_mul_of_nonneg_left one (show 0 ≤ Z₀ * x ^ 24 by positivity)]

theorem trace_tilt {β d c ν : ℝ}
    (hx : 8 ≤ x) (pd : 0 < d) (pc : 0 < c) (ps : 4 * |β| ≤ 1 / x ^ 2)
    (height : c ≤ |β| * x ^ 6) (wide : 4 * (1 / c) / d ≤ x)
    (rate : 28 * 13 * 196 / (ν ^ 3) ≤ x) (pv : 0 < ν) :
    halfHeight β ≤ (1 / c) / (1 / x ^ 6) ∧ (1 / c) / (1 / x ^ 6) ≤ d * x ^ 12 / 4 ∧
    13 * rise (d * x ^ 12) β ≤ ν ^ 3 * (d * x ^ 12) / 28 := by
  have hx' : 1 ≤ x := by linarith
  have px := zero_lt_one.trans_le hx'
  have pp : 0 < |β| := pos_of_mul_pos_left (pc.trans_le height) (by positivity)
  have bound := (le_div_iff₀ (by positivity)).mp ps
  have tiny : |β| ≤ 1 / 20 := by
    linarith only [bound,mul_le_mul_of_nonneg_left (show 64 ≤ x ^ 2 by nlinarith) pp.le]
  have prod := (halfHeight_bounds pp tiny).2.2
  rw [div_div_eq_mul_div,div_one]
  refine ⟨?_,?_,?_⟩
  · rw [one_div,inv_mul_eq_div,le_div_iff₀ pc]
    apply le_of_mul_le_mul_left _ pp
    linarith only [mul_le_mul_of_nonneg_right prod pc.le,height]
  · have cost := (div_le_iff₀ pd).mp (wide.trans (le_self_pow₀ hx' (by decide : 6 ≠ 0)))
    linarith only [mul_le_mul_of_nonneg_right cost (pow_nonneg px.le 6)]
  have le := (div_le_iff₀ (by positivity)).mp
    (rate.trans (le_self_pow₀ hx' (by decide : 2 ≠ 0)))
  have ok : 28 * 13 * 196 * |β| ≤ ν ^ 3 := by
    linarith only [mul_le_mul_of_nonneg_right le pp.le,
      mul_le_mul_of_nonneg_left bound (show 0 ≤ ν ^ 3 by positivity),
      show 0 ≤ ν ^ 3 by positivity]
  unfold rise
  linarith only [mul_le_mul_of_nonneg_right ok (show 0 ≤ d * x ^ 12 by positivity)]

end TraceGrid

end SquarePacking.WastedSpace.SharpWaste.Gap
