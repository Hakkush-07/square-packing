module

public import SquarePacking.WastedSpace.SharpWaste.Gap.LocalWaste
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two variation deficits on the waste scale
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

/-- The fixed mesh loss goes to zero when the board tends to infinity
first and then the step and sampling tolerances tend to zero. -/
def meshLoss (x S η ε ζ : ℝ) :=
  298 * η + (8 + 4 * S) * ε + 48 * ζ * (S + 1) + (4 * S + η) / x ^ 5

theorem field_loss_bound {p q x w S η ε ζ : ℝ}
    (px : 0 < x) (pw : 0 < w) (sep : 2 * (q * (1 / x ^ 6)) < p)
    (ns : 0 ≤ S) (nh : 0 ≤ η) (ne : ε ∈ Icc 0 1) (nz : 0 ≤ ζ) :
    fieldLoss x p q w S η ε ζ ≤
      ENNReal.ofReal (meshLoss x S η ε ζ * ((p - 2 * (q * (1 / x ^ 6))) * w * x ^ 24)) := by
  let C := p - 2 * (q * (1 / x ^ 6))
  let T := C * w * x ^ 24
  let A := 81 * η + (8 + 4 * S) * ε + (4 * S + η) / x ^ 5
  let B := 217 * η + 48 * ζ * (S + 1)
  have pc : 0 < C := sub_pos.mpr sep
  have pt : 0 < T := by unfold T; positivity
  have he := ne.1
  have na : 0 ≤ A := by unfold A; positivity
  have nb : 0 ≤ B := by unfold B; positivity
  have nw : 0 ≤ (4 - 4 * ε) * w := mul_nonneg (by linarith [ne.2]) pw.le
  have cap : 0 ≤ 1 + 1 / x ^ 5 := by positivity
  have eq : meshLoss x S η ε ζ = A + B := by unfold meshLoss A B; ring
  rw [eq,add_mul,ENNReal.ofReal_add (mul_nonneg na pt.le) (mul_nonneg nb pt.le)]
  unfold fieldLoss
  dsimp only
  apply add_le_add
  · rw [tsub_le_iff_right,← ENNReal.ofReal_mul cap,← ENNReal.ofReal_mul pw.le,
      longFloor,← ENNReal.ofReal_mul pc.le,← ENNReal.ofReal_mul (mul_nonneg pc.le nw)]
    apply le_trans _ (ENNReal.ofReal_add_le ..)
    apply ENNReal.ofReal_le_ofReal
    have aux : (1 + 1 / x ^ 5) * (4 * S + η) ≤ A + (4 - 4 * ε) * (S - 20 * η - 2 * ε) := by
      unfold A
      simp only [div_eq_mul_inv]
      linarith only [mul_nonneg he nh,sq_nonneg ε]
    apply le_trans (le_of_eq (show _ = ((1 + 1 / x ^ 5) * (4 * S + η)) * T by
      unfold T C; ring))
    apply (mul_le_mul_of_nonneg_right aux pt.le).trans_eq
    unfold T C
    ring
  rw [tsub_le_iff_right,← ENNReal.ofReal_mul pw.le,restartFloor]
  apply le_trans _ (ENNReal.ofReal_add_le ..)
  apply ENNReal.ofReal_le_ofReal
  unfold B
  exact le_of_eq (by ring)

end SquarePacking.WastedSpace.SharpWaste.Gap
