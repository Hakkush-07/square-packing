module

public import SquarePacking.WastedSpace.SharpWaste.Gap.HistorySequence
public import SquarePacking.WastedSpace.SharpWaste.Gap.ReturnRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Large board estimates at fixed mesh parameters -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint FourAngles
open scoped Topology

/-- Once the number of fine steps is fixed, even their combined crossing
cost has smaller order than the area scale used for the starts. -/
theorem late_board {a S b C err : ℝ} (pa : 0 < a) (ps : 0 < S) (pb : 0 < b)
    (pe : 0 < err) (g d : ℕ) :
    ∀ᶠ x : ℝ in atTop, 8 ≤ x ∧ d * a ≤ x ∧ 2 * (d * a) + 6 ≤ b ^ 3 * x ∧
      25600 * √(2 * a) * (128 * S + 1) ≤ b * x ^ 6 ∧ 1 ≤ S * (a * x ^ 12) ∧
      ∀ {n : ℕ} {L δ : ℝ} (P : Packing (Fin n) L L), 0 ≤ L → 0 < δ → δ ≤ slopeCutoffAngle →
        P.waste ≤ C * x ^ 18 →
          24 * g * (∫⁻ t, lineFlux (returnVelocity P δ) t) ≤ ENNReal.ofReal (err * x ^ 24) := by
  obtain ⟨V,pv,flux⟩ := total_flux
  have sixth : Tendsto (fun x : ℝ => x ^ 6) atTop atTop := tendsto_pow_atTop (by decide)
  have twelfth : Tendsto (fun x : ℝ => x ^ 12) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [eventually_ge_atTop 8,eventually_ge_atTop (d * a),
    eventually_ge_atTop ((2 * (d * a) + 6) / b ^ 3),
    (sixth.const_mul_atTop pb).eventually
      (eventually_ge_atTop (25600 * √(2 * a) * (128 * S + 1))),
    ((twelfth.const_mul_atTop pa).const_mul_atTop ps).eventually (eventually_ge_atTop 1),
    (sixth.atTop_mul_const pe).eventually (eventually_ge_atTop (24 * g * V * C))]
      with x hx hd hb large long h
  refine ⟨hx,hd,?_,large,long,?_⟩
  · exact (div_le_iff₀' (by positivity)).mp hb
  intro n L δ P hl hp cap cheap
  have hs : δ ≤ π / 8 := by unfold slopeCutoffAngle at cap; linarith [pi_pos]
  apply (mul_le_mul_right (flux P hl hp hs .vertical) _).trans
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ x ^ 18 by positivity),
      mul_le_mul_of_nonneg_left cheap (by positivity : 0 ≤ 24 * g * V)])

/-- A single strip height, independent of the mesh, contains the entire
interval enlarged by the maximal drift on either side. -/
theorem ClockSection.strip_bound {n : ℕ} {L δ p x a r σ B w e z i j : ℝ}
    {P : Packing (Fin n) L L} {positive : Bool}
    (col : ClockSection P δ p x a r σ B w e positive .horizontal z i j)
    (scale : L = x ^ 30) (px : 0 < x) (acc : σ ≤ 1) (speed : p * x ^ 6 ≤ 2 * √(2 * a)) :
    let S := 2 * (1 - r) / a ^ 2
    j - i ≤ (S + 1) * x ^ 24 ∧ j - i + 4 * p * L ≤ (S + 1 + 8 * √(2 * a)) * x ^ 24 := by
  intro S
  have obs : |(j - i) / x ^ 24 - S| ≤ σ := col.2.2.1.2.2.2.2.2.1
  have span := (div_le_iff₀ (by positivity : 0 < x ^ 24)).mp
    (show (j - i) / x ^ 24 ≤ S + 1 by linarith only [(abs_le.mp obs).2,acc])
  refine ⟨span,?_⟩
  rw [scale]
  linarith only [span,mul_le_mul_of_nonneg_right speed (by positivity : 0 ≤ x ^ 24)]

end SquarePacking.WastedSpace.SharpWaste.Gap
