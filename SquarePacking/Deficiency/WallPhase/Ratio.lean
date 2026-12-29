module

public import SquarePacking.Deficiency.WallPhase.Fit
public import SquarePacking.Deficiency.WallShift.Gain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cancellation of the two column slopes

Use one free constant per column and center. The opposite signs in the
correction come from taking the conjugate of the initial character. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPhase

open WastedSpace.SharpWaste

open WallShift Spans
open scoped ComplexConjugate

variable {H K : ℝ → ℂ} {p q z d a b : ℝ}

theorem deviation_le_two (pd : 0 < d) (s z : ℝ) (unit : ∀ x, ‖H x‖ ≤ 1) :
    meanDeviation H s d z ≤ 2 := by
  unfold meanDeviation deviation
  apply le_trans (mul_le_mul_right
    (iInf_le _ (⟨1, norm_one⟩ : {c : ℂ // ‖c‖ = 1})) _)
  have step (x : ℝ) : ‖corrected H s x - 1‖ ≤ 2 :=
    (norm_sub_le ..).trans (by
      rw [corrected, norm_mul, norm_gridPhase, mul_one, norm_one]; linarith [unit x])
  apply le_trans (mul_le_mul_right (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (step x)) _)
  rw [setLIntegral_const, span_volume, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (by positivity), show d / 2 * (2 * (2 * (1 / d))) = 2 by field_simp]
  simp

private theorem unit_cancel {x : ℂ} (hx : ‖x‖ = 1) : conj x * x = 1 := by
  rw [Complex.conj_mul', hx, Complex.ofReal_one, one_pow]

private theorem pair_point (unit : ∀ x, ‖H x‖ = 1) {c : ℂ} (hc : ‖c‖ = 1)
    {e : ℂ} (he : ‖e‖ = 1) (p q d x : ℝ) :
    ‖corrected (fun y => K y * conj (H y)) ((q - p) * d) x - e * conj c‖ ≤
      ‖corrected H (p * d) x - c‖ + ‖corrected K (q * d) x - e‖ := by
  let A := corrected H (p * d) x
  let Z := corrected (fun y => K y * conj (H y)) ((q - p) * d) x
  have na : ‖A‖ = 1 := by rw [show A = H x * gridPhase (p * d * x) from rfl,
    norm_mul, unit, norm_gridPhase, one_mul]
  have eq : Z * A = corrected K (q * d) x := by
    unfold Z A corrected
    dsimp only
    rw [mul_mul_mul_comm, mul_assoc (K x), unit_cancel (unit x), mul_one,
      ← gridPhase_add, show (q - p) * d * x + p * d * x = q * d * x by ring]
  change ‖Z - _‖ ≤ ‖A - c‖ + _
  rw [← mul_one ‖Z - _‖, ← na, ← norm_mul, sub_mul, eq, add_comm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ e _).trans (add_le_add le_rfl ?_)
  have ec : e * conj c * c = e := by rw [mul_assoc, unit_cancel hc, mul_one]
  calc
    _ = ‖e * conj c * c - e * conj c * A‖ := by rw [ec]
    _ ≤ _ := by rw [← mul_sub, norm_mul, norm_mul, he, RCLike.norm_conj, hc,
      one_mul, one_mul, norm_sub_rev]

theorem pair_fit (pd : 0 < d) (na : 0 ≤ a) (nb : 0 ≤ b) (m : Measurable H)
    (unit : ∀ x, ‖H x‖ = 1) (first : Fit H p d z a) (last : Fit K q d z b) :
    meanDeviation (fun x => K x * conj (H x)) ((q - p) * d) d z ≤
      ENNReal.ofReal ((a + b) / 2) := by
  obtain ⟨c, hc, f⟩ := first
  obtain ⟨e, he, g⟩ := last
  have mc : Measurable fun x => ENNReal.ofReal ‖corrected H (p * d) x - c‖ := by
    unfold corrected
    exact ((m.mul (continuous_gridPhase.measurable.comp (measurable_const.mul measurable_id'))).sub
      measurable_const).norm.ennreal_ofReal
  unfold meanDeviation deviation
  have h : ‖e * conj c‖ = 1 := by rw [norm_mul, he, RCLike.norm_conj, hc, one_mul]
  apply le_trans (mul_le_mul_right
    (iInf_le _ (⟨_, h⟩ : {w : ℂ // ‖w‖ = 1})) _)
  apply le_trans (mul_le_mul_right (lintegral_mono (fun x =>
    (ENNReal.ofReal_le_ofReal (pair_point (K := K) unit hc he p q d x)).trans
      ENNReal.ofReal_add_le)) _)
  rw [lintegral_add_left mc]
  apply (mul_le_mul_right (add_le_add f g) _).trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact congrArg ENNReal.ofReal (by field_simp)

end SquarePacking.Deficiency.WallPhase
