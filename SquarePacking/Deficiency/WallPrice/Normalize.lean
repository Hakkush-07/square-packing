module

public import SquarePacking.Deficiency.WallPrice.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Normalize the three local rectangle costs

The length, peak, transverse and pair terms retain the scales
of the physical estimates until this step. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPrice

open WastedSpace.SharpWaste

variable {s z D e E R : ℝ}

/-- The high variation and the response are charged once each.
Only the error terms contain floors, exceptions, Jacobian losses
and the cost of the displaced endpoint. -/
theorem normalize
    (pos : 0 < s) (small : 3 * s ≤ 1) (lo : s ^ 2 ≤ z) (hi : z * s ^ 2 ≤ 1)
    (pd : 0 < D) (eq : D ^ 2 = 8 * z) (pe : 0 < e) (pE : 0 < E) (side : R = E / e)
    {u μ A : ℝ} (nu : 0 ≤ u) {I S X : Set ℝ} (ms : MeasurableSet S)
    {high response floor jump jumpFee joint travel phase : ℝ≥0∞} :
    let lam := s ^ 4
    let h := lam / e ^ 2
    let H := e / s ^ 2
    let b := s ^ 2 * e
    let p := z * lam
    let diff := ENNReal.ofReal (12 * h) * ENNReal.ofReal A
    let peak := ENNReal.ofReal μ * volume S + ENNReal.ofReal (1 + u) *
      (ENNReal.ofReal (1 / 2) * high + floor)
    volume (I \ S) ≤ 2 * (volume X + ENNReal.ofReal (6 * A / H)) →
    jump ≤ ENNReal.ofReal (1 + 4 * u) * (ENNReal.ofReal (1 / 4) * (2 * response)) + jumpFee →
    ENNReal.ofReal p * volume S ≤
      ENNReal.ofReal (p / (D * e)) * peak +
        (ENNReal.ofReal (D * e / 8 + b / 2) * jump +
          (ENNReal.ofReal (2 * b + 2 * H ^ 3) * diff +
            ENNReal.ofReal H * (joint + travel)) +
          (ENNReal.ofReal (1 / 4) * phase + ENNReal.ofReal (4 * p * H) * diff)) →
    let T := high / ENNReal.ofReal E
    let N := (2 * response) / ENNReal.ofReal (h * E)
    let V := (12 * ENNReal.ofReal A) / ENNReal.ofReal E
    let extraTop := ENNReal.ofReal μ * volume S + ENNReal.ofReal u *
      (ENNReal.ofReal (1 / 2) * high) + ENNReal.ofReal (1 + u) * floor
    let extraJump := ENNReal.ofReal (4 * u) * (ENNReal.ofReal (1 / 4) * (2 * response)) + jumpFee
    let err := ENNReal.ofReal p * (2 * volume X) + ENNReal.ofReal (p / (D * e)) * extraTop +
      ENNReal.ofReal (D * e / 8 + b / 2) * extraJump +
      ENNReal.ofReal (2 * H ^ 3) * diff +
      ENNReal.ofReal H * (joint + travel) + ENNReal.ofReal (1 / 4) * phase
    ENNReal.ofReal (4 * D) * volume I ≤ ENNReal.ofReal R *
      (2 * T + ENNReal.ofReal (1 + 2 * s) * N + ENNReal.ofReal (104 * s) * V) +
        ENNReal.ofReal (32 / (D * lam)) * err := by
  intro lam h H b p diff peak lost fee gain T N V extraTop extraJump err
  have pH : 0 < H := by positivity
  have ph : 0 < h := by positivity
  have split (Y : ℝ≥0∞) {r c : ℝ} (pr : 0 < r) (nc : 0 ≤ c) :
      ENNReal.ofReal (c * r) * (Y / ENNReal.ofReal r) = ENNReal.ofReal c * Y := by
    rw [ENNReal.ofReal_mul nc,mul_assoc,
      ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr pr).ne' ENNReal.ofReal_ne_top]
  apply finite_price pos small lo hi pd eq pe pE side
    (kept := volume S) (T := T) (N := N) (V := V) (peak := peak) (jump := jump)
    (joint := joint) (travel := travel) (phase := phase) (diff := diff)
    (miss := 2 * volume X) (extraTop := extraTop) (extraJump := extraJump) _ _ _ _ gain
  · have sub : volume I ≤ volume S + volume (I \ S) := by
      rw [← measure_inter_add_sdiff I ms]
      exact add_le_add (measure_mono inter_subset_right) le_rfl
    apply (sub.trans (add_le_add le_rfl lost)).trans_eq
    change _ = volume S + (ENNReal.ofReal (E / H) * V + _)
    unfold V
    rw [show E / H = (1 / H) * E by ring,split _ pE (by positivity),
      show 6 * A / H = 6 * ((1 / H) * A) by ring,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_ofNat]
    ring
  · apply le_of_eq
    unfold T peak extraTop
    rw [show E / 2 = 1 / 2 * E by ring,split _ pE (by norm_num),
      ENNReal.ofReal_add zero_le_one nu, ENNReal.ofReal_one]
    ring
  · apply fee.trans_eq
    change _ = ENNReal.ofReal (h * E / 4) * N + extraJump
    unfold N extraJump
    rw [show h * E / 4 = 1 / 4 * (h * E) by ring,split _ (mul_pos ph pE) (by norm_num),
      ENNReal.ofReal_add zero_le_one (by positivity : (0:ℝ) ≤ 4 * u),ENNReal.ofReal_one]
    ring
  · apply le_of_eq
    change diff = ENNReal.ofReal (h * E) * V
    unfold V diff
    rw [split _ pE ph.le, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 12),ENNReal.ofReal_ofNat]
    ring

end SquarePacking.Deficiency.WallPrice
