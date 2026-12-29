module

public import SquarePacking.Deficiency.WallPrice.Account
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite error at one pair of columns

The whole inner length bounds every occurrence of the retained
length in the error. The price is independent of the exceptional
set left after both peak deletions. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPrice

open WastedSpace.SharpWaste

open Spans Charging

/-- The part of W16 left after reserving the leading response.
The variable diff bounds the integral of the absolute tilt change. -/
def displacement (u rate H : ℝ) (miss len diff side potential shift : ℝ≥0∞) :=
  ENNReal.ofReal (1 + 4 * u) * (ENNReal.ofReal (3 / 2) * side + potential + shift) +
    (ENNReal.ofReal rate * diff + ENNReal.ofReal H * (miss + ENNReal.ofReal 10 * len))

/-- Error in physical length units. Here high is the unnormalized
high variation, resp the integral of the response, and A the local
variation mass on the enlarged rectangle. -/
def residual (s z D e u μ : ℝ)
    (len bad high resp A floor jumpFee joint travel phase : ℝ≥0∞) :=
  let lam := s ^ 4
  let h := lam / e ^ 2
  let H := e / s ^ 2
  let b := s ^ 2 * e
  let p := z * lam
  let diff := ENNReal.ofReal (12 * h) * A
  let extraTop := ENNReal.ofReal μ * len + ENNReal.ofReal u *
    (ENNReal.ofReal (1 / 2) * high) + ENNReal.ofReal (1 + u) * floor
  let extraJump := ENNReal.ofReal (4 * u) * (ENNReal.ofReal (1 / 4) * (2 * resp)) + jumpFee
  ENNReal.ofReal (32 / (D * lam)) *
    (ENNReal.ofReal p * (2 * bad) + ENNReal.ofReal (p / (D * e)) * extraTop +
      ENNReal.ofReal (D * e / 8 + b / 2) * extraJump +
      ENNReal.ofReal (2 * H ^ 3) * diff +
      ENNReal.ofReal H * (joint + travel) + ENNReal.ofReal (1 / 4) * phase)

private theorem displaced {u rate H : ℝ}
    {miss len kept diff actual side potential shift jump resp : ℝ≥0∞}
    (length : kept ≤ len) (change : actual ≤ diff)
    (jumpCost : jump ≤ ENNReal.ofReal (1 + 4 * u) *
        ((ENNReal.ofReal (1 / 4) * (2 * resp) + ENNReal.ofReal (3 / 2) * side + potential) +
          shift) +
      (ENNReal.ofReal rate * actual +
        ENNReal.ofReal H * (miss + ENNReal.ofReal 10 * kept))) :
    jump ≤ ENNReal.ofReal (1 + 4 * u) * (ENNReal.ofReal (1 / 4) * (2 * resp)) +
      displacement u rate H miss len diff side potential shift := by
  unfold displacement
  apply jumpCost.trans
  conv_rhs =>
    rw [← add_assoc, ← mul_add]
    lhs
    rhs
    simp only [← add_assoc]
  exact add_le_add le_rfl (add_le_add (mul_le_mul_right change _)
    (mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right length _)) _))

variable {ι : Type} {tile : ι → UnitSquare} {δ W μ : ℝ} {I : Finset ℤ}
    {Q : ↥I → Tube tile δ} {T : ↥I → Work} {q w : Point → ℝ≥0∞}
    {y t s z D e E u rate : ℝ}

/-- Combine the gain and signed endpoint estimates on the very same
retained set. The two enlarged rectangles need only lie in B. -/
theorem combine
    (pos : 0 < s) (small : 3 * s ≤ 1) (lo : s ^ 2 ≤ z) (hi : z * s ^ 2 ≤ 1)
    (pd : 0 < D) (eq : D ^ 2 = 8 * z) (pe : 0 < e) (pE : 0 < E) (nu : 0 ≤ u)
    (mq : Measurable q) (mw : Measurable w)
    {J M B P X S : Set ℝ} (jb : J ⊆ B) (mb : M ⊆ B) (ms : MeasurableSet S) (sub : S ⊆ P)
    (fin : (∫⁻ a in Icc y t ×ˢ M, w a) ≠ ∞)
    {actual jump miss side potential shift floor joint travel phase : ℝ≥0∞} :
    let lam := s ^ 4
    let h := lam / e ^ 2
    let H := e / s ^ 2
    let b := s ^ 2 * e
    let p := z * lam
    let A := ∫⁻ a in Icc y t ×ˢ M, w a
    let high := WallPeaks.high Q T W μ y t M
    let resp := ∫⁻ a in Icc y t ×ˢ J, q a
    let diff := ENNReal.ofReal (12 * h) * A
    let peak := ENNReal.ofReal μ * volume S + ENNReal.ofReal (1 + u) *
      (ENNReal.ofReal (1 / 2) * high + floor)
    volume (P \ S) ≤ 2 * (volume X + ENNReal.ofReal (6 * A.toReal / H)) →
    actual ≤ diff →
    jump ≤ ENNReal.ofReal (1 + 4 * u) *
        ((ENNReal.ofReal (1 / 4) * (2 * resp) + ENNReal.ofReal (3 / 2) * side + potential) +
          shift) +
      (ENNReal.ofReal rate * actual +
        ENNReal.ofReal H * (miss + ENNReal.ofReal 10 * volume S)) →
    ENNReal.ofReal p * volume S ≤
      ENNReal.ofReal (p / (D * e)) * peak +
        (ENNReal.ofReal (D * e / 8 + b / 2) * jump +
          (ENNReal.ofReal (2 * b + 2 * H ^ 3) * diff +
            ENNReal.ofReal H * (joint + travel)) +
          (ENNReal.ofReal (1 / 4) * phase + ENNReal.ofReal (4 * p * H) * diff)) →
    let extra := displacement u rate H miss (volume P) diff side potential shift
    ENNReal.ofReal (4 * D) * volume P ≤
      ENNReal.ofReal (E / e) * (∫⁻ a in B, account Q T W μ q w s h E y t a) +
        residual s z D e u μ (volume P) (volume X) high resp A floor extra joint travel phase := by
  intro lam h H b p A high resp diff peak lost change cost gain extra
  have paid := displaced (measure_mono sub) change cost
  have real : ENNReal.ofReal A.toReal = A := ENNReal.ofReal_toReal fin
  have est := normalize pos small lo hi pd eq pe pE rfl (μ := μ) (A := A.toReal) nu ms
    (high := high) (floor := floor) (joint := joint) (travel := travel)
    (phase := phase) lost paid
  rw [real] at est
  apply (est gain).trans
  apply add_le_add (mul_le_mul_right (enlarge Q T mq mw jb mb s h E) _)
  unfold residual
  dsimp only
  gcongr

/-- The exceptional sets may be replaced by any uniform estimates. -/
theorem residual_mono {s z D e u μ : ℝ}
    {len bad bad' high resp A floor extra extra' joint travel phase phase' : ℝ≥0∞}
    (lost : bad ≤ bad') (fee : extra ≤ extra') (fit : phase ≤ phase') :
    residual s z D e u μ len bad high resp A floor extra joint travel phase ≤
      residual s z D e u μ len bad' high resp A floor extra' joint travel phase' := by
  unfold residual
  dsimp only
  gcongr

end SquarePacking.Deficiency.WallPrice
