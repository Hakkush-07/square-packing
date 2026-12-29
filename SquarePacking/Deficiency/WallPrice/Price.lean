module

public import SquarePacking.Deficiency.WallPrice.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The leading coefficient on a sampled jump

Keep all masses in nonnegative extended reals. The jump price
is exact even before taking packing and height limits. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPrice

open WastedSpace.SharpWaste

variable {s z D e E R : ℝ}

theorem priced_jump
    (pos : 0 < s) (small : 3 * s ≤ 1) (lo : s ^ 2 ≤ z) (hi : z * s ^ 2 ≤ 1)
    (pd : 0 < D) (eq : D ^ 2 = 8 * z) (pe : 0 < e) (pE : 0 < E) (side : R = E / e)
    (L T N V err : ℝ≥0∞) :
    let lam := s ^ 4
    let h := lam / e ^ 2
    let H := e / s ^ 2
    let b := s ^ 2 * e
    let p := z * lam
    ENNReal.ofReal p * L ≤
      ENNReal.ofReal (p / (D * e) * (E / 2)) * T +
      ENNReal.ofReal ((D * e / 8 + b / 2) * (h * E / 4)) * N +
      ENNReal.ofReal (p * (E / H) + (2 * b + 4 * p * H) * (h * E)) * V + err →
    ENNReal.ofReal (4 * D) * L ≤ ENNReal.ofReal R *
      (2 * T + ENNReal.ofReal (1 + 2 * s) * N + ENNReal.ofReal (104 * s) * V) +
        ENNReal.ofReal (32 / (D * lam)) * err := by
  intro lam h H b p gain
  obtain ⟨target,high,normal,coarse⟩ := coefficients pos small lo hi pd eq pe pE side
  have pr : 0 < R := side.symm ▸ div_pos pE pe
  have pk : 0 ≤ 32 / (D * lam) := by positivity
  have test := mul_le_mul_right gain (ENNReal.ofReal (32 / (D * lam)))
  change 32 / (D * lam) * p = _ at target
  rw [← mul_assoc,← ENNReal.ofReal_mul pk,target] at test
  apply test.trans
  rw [mul_add,mul_add,mul_add,mul_add (ENNReal.ofReal R),mul_add (ENNReal.ofReal R),
    ← mul_assoc,← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul pk,
    ← ENNReal.ofReal_mul pk,← ENNReal.ofReal_mul pk]
  apply add_le_add _ le_rfl
  apply add_le_add
  · apply add_le_add
    · change ENNReal.ofReal (32 / (D * lam) * (p / (D * e) * (E / 2))) * T ≤ _
      rw [show 32 / (D * lam) * (p / (D * e) * (E / 2)) = 2 * R from high,
        ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
      exact le_of_eq (by ac_rfl)
    rw [← mul_assoc (ENNReal.ofReal R),← ENNReal.ofReal_mul pr.le,mul_comm R]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal normal) _
  rw [← mul_assoc (ENNReal.ofReal R),← ENNReal.ofReal_mul pr.le,mul_comm R]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal coarse) _

end SquarePacking.Deficiency.WallPrice
