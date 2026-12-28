module

public import SquarePacking.WastedSpace.SharpWaste.LineEnergy
public import SquarePacking.WastedSpace.SharpWaste.SignedError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Energy of the signed field on full straight lines

For the signed field the cost of large inclinations is absorbed by
the same term that paid for the displacement of trajectories.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

/-- Uniform two-scale estimate. The cap `δ` of the signed field may be chosen
independently of the transport cutoff `τ`, subject to `τ ≤ δ²`. -/
theorem exists_signed_lineEnergy_bound :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {k n : ℕ} {r τ δ ε : ℝ},
      0 < τ → τ ≤ η → 0 < δ → δ ≤ Real.pi / 8 → τ ≤ δ ^ 2 →
      0 < ε → ε ≤ r → ε ≤ 1 - r →
      ∀ (P : Packing (Fin n) (k + r) (k + r)) (d : TransportDirection),
      volume {x ∈ Icc 0 (k + r) | lineEnergy d (signedField P.pinwheelCompletion δ) x ≤
          ENNReal.ofReal ((2 - τ ^ 2) * (1 - r - ε))} ≤
        ENNReal.ofReal (C * (P.waste / τ + τ * P.waste ^ 2) / ε) := by
  obtain ⟨A, η, hA, hη, energy⟩ := exists_lineEnergy_bound
  obtain ⟨B, hB, miss⟩ := exists_signed_missedTilt_bound
  obtain ⟨D, hD, angles⟩ := exists_realPacking_angularEnergy_bound.{0}
  refine ⟨A + 2 * B + 8 * D, min η 1, by positivity, lt_min hη one_pos, ?_⟩
  intro k n r τ δ ε ht hs hp hδ hτ he hr hu P d
  let G := signedField P.pinwheelCompletion δ
  have hL : 0 ≤ (k : ℝ) + r := add_nonneg (Nat.cast_nonneg _) (he.le.trans hr)
  have cG : Continuous G :=
    (contDiff_signedField _ (P.pinwheelCompletion_disjoint hL hL) hp).continuous
  have eq : lineEnergy d (fun p => |G p|) = lineEnergy d G := by
    simp only [lineEnergy, sq_abs]
  have h := energy ht (hs.trans (min_le_left ..)) he hr hu P d cG.abs.measurable
  rw [eq] at h
  rw [ENNReal.ofReal_div_of_pos he]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr he).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  have hE := P.waste_nonneg hL hL
  have en : 0 ≤ P.angularEnergy := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (h.trans (add_le_add le_rfl (mul_le_mul_right (miss P hL hp hδ hτ) _))).trans
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * τ),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h₁ := hs.trans (min_le_right ..)
  have h₂ : τ * P.waste ≤ P.waste / τ := (mul_le_of_le_one_left hE h₁).trans
    ((le_div_iff₀ ht).mpr (mul_le_of_le_one_right hE h₁))
  linarith only [mul_le_mul_of_nonneg_left h₂ hB.le,
    mul_le_mul_of_nonneg_left (angles _ P hL hL) ht.le,
    show 0 ≤ B * (τ * P.waste ^ 2) by positivity, show 0 ≤ D * (P.waste / τ) by positivity]

end SquarePacking.WastedSpace.SharpWaste
