module

public import SquarePacking.Deficiency.WallPrice.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From the finite gain and jump estimates to the wall price

Separate the four leading contributions before taking limits.
The omitted lengths, the peak excess and the jump excess enter
with their physical units. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPrice

open WastedSpace.SharpWaste

variable {s z D e E R : ℝ}

/-- Use T for the high variation divided by E, N for twice the
transverse response divided by h E, and V for twelve times the
local variation mass divided by E. -/
theorem finite_price
    (pos : 0 < s) (small : 3 * s ≤ 1) (lo : s ^ 2 ≤ z) (hi : z * s ^ 2 ≤ 1)
    (pd : 0 < D) (eq : D ^ 2 = 8 * z) (pe : 0 < e) (pE : 0 < E) (side : R = E / e)
    {L kept T N V peak jump joint travel phase diff miss extraTop extraJump : ℝ≥0∞} :
    let lam := s ^ 4
    let h := lam / e ^ 2
    let H := e / s ^ 2
    let b := s ^ 2 * e
    let p := z * lam
    L ≤ kept + (ENNReal.ofReal (E / H) * V + miss) →
    peak ≤ ENNReal.ofReal (E / 2) * T + extraTop →
    jump ≤ ENNReal.ofReal (h * E / 4) * N + extraJump →
    diff ≤ ENNReal.ofReal (h * E) * V →
    ENNReal.ofReal p * kept ≤
      ENNReal.ofReal (p / (D * e)) * peak +
        (ENNReal.ofReal (D * e / 8 + b / 2) * jump +
          (ENNReal.ofReal (2 * b + 2 * H ^ 3) * diff +
            ENNReal.ofReal H * (joint + travel)) +
          (ENNReal.ofReal (1 / 4) * phase + ENNReal.ofReal (4 * p * H) * diff)) →
    let err := ENNReal.ofReal p * miss + ENNReal.ofReal (p / (D * e)) * extraTop +
      ENNReal.ofReal (D * e / 8 + b / 2) * extraJump +
      ENNReal.ofReal (2 * H ^ 3) * diff +
      ENNReal.ofReal H * (joint + travel) + ENNReal.ofReal (1 / 4) * phase
    ENNReal.ofReal (4 * D) * L ≤ ENNReal.ofReal R *
      (2 * T + ENNReal.ofReal (1 + 2 * s) * N + ENNReal.ofReal (104 * s) * V) +
        ENNReal.ofReal (32 / (D * lam)) * err := by
  intro lam h H b p width high normal var gain err
  have pz : 0 < z := lt_of_lt_of_le (by positivity) lo
  have nn : 0 ≤ p := by positivity
  have nb : 0 ≤ b := by positivity
  have nh : 0 ≤ H := by positivity
  rw [ENNReal.ofReal_add (by positivity : 0 ≤ 2 * b) (by positivity),add_mul] at gain
  apply priced_jump pos small lo hi pd eq pe pE side L T N V err
  change ENNReal.ofReal p * L ≤ ENNReal.ofReal (p / (D * e) * (E / 2)) * T +
    ENNReal.ofReal ((D * e / 8 + b / 2) * (h * E / 4)) * N +
    ENNReal.ofReal (p * (E / H) + (2 * b + 4 * p * H) * (h * E)) * V + err
  have k := mul_le_mul_right width (ENNReal.ofReal p)
  rw [mul_add] at k
  apply k.trans
  apply (add_le_add gain le_rfl).trans
  have use := add_le_add (mul_le_mul_right high (ENNReal.ofReal (p / (D * e))))
    (add_le_add (add_le_add (mul_le_mul_right normal (ENNReal.ofReal (D * e / 8 + b / 2)))
      (add_le_add (add_le_add (mul_le_mul_right var (ENNReal.ofReal (2 * b)))
        (le_refl (ENNReal.ofReal (2 * H ^ 3) * diff)))
        (le_refl (ENNReal.ofReal H * (joint + travel)))))
      (add_le_add (le_refl (ENNReal.ofReal (1 / 4) * phase))
        (mul_le_mul_right var (ENNReal.ofReal (4 * p * H)))))
  apply (add_le_add use le_rfl).trans_eq
  unfold err
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ p / (D * e)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ D * e / 8 + b / 2),
    ENNReal.ofReal_add (by positivity : 0 ≤ p * (E / H)) (by positivity),
    ENNReal.ofReal_mul nn,ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * b + 4 * p * H),
    ENNReal.ofReal_add (by positivity : 0 ≤ 2 * b) (by positivity)]
  ring

end SquarePacking.Deficiency.WallPrice
