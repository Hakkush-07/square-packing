module

public import SquarePacking.WastedSpace.SharpWaste.Spans.PathExceptions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Thinning one sample for both spans

Impose the exceptional-height test at the original height and both
translated heights. Even after the three deletions the same set of
heights may be used at the start of either span.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

theorem triple_loss {X : Set ℝ} (mx : MeasurableSet X) {B : ℝ}
    (nb : 0 ≤ B) (cost : volume X ≤ ENNReal.ofReal B) (p : ℝ) :
    ∃ V : Set ℝ, MeasurableSet V ∧ volume V ≤ ENNReal.ofReal (3 * B) ∧
      ∀ z ∉ V, z ∉ X ∧ z + p ∉ X ∧ z + -p ∉ X := by
  let Y := fun h : ℝ => (fun z => z + h) ⁻¹' X
  have m (h) : MeasurableSet (Y h) := (measurable_id'.add_const h) mx
  have c (h) : volume (Y h) ≤ ENNReal.ofReal B :=
    ((measurePreserving_add_right volume h).measure_preimage mx.nullMeasurableSet).trans_le cost
  refine ⟨X ∪ (Y p ∪ Y (-p)),mx.union ((m _).union (m _)),?_,?_⟩
  · apply (measure_union_le ..).trans
    apply (add_le_add cost ((measure_union_le ..).trans (add_le_add (c p) (c (-p))))).trans
    rw [← ENNReal.ofReal_add nb nb,← ENNReal.ofReal_add nb (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact fun z h => ⟨fun a => h (.inl a),fun a => h (.inr (.inl a)),fun a => h (.inr (.inr a))⟩

theorem thin_energy {f : ℝ → ℝ} {S V : Set ℝ} {Q B T σ : ℝ}
    (ms : MeasurableSet S) (mv : MeasurableSet V) (size : volume V ≤ ENNReal.ofReal B)
    (top : ∀ t ∈ S, |f t| ≤ T) (loss : T ^ 2 * B ≤ σ) (nn : 0 ≤ σ)
    (energy : ENNReal.ofReal Q ≤ ∫⁻ t in S, ENNReal.ofReal (f t ^ 2)) :
    ENNReal.ofReal (Q - σ) ≤ ∫⁻ t in S \ V, ENNReal.ofReal (f t ^ 2) := by
  have cover : S ⊆ (S \ V) ∪ (S ∩ V) := fun t ht => by
    by_cases tv : t ∈ V
    · exact .inr ⟨ht,tv⟩
    exact .inl ⟨ht,tv⟩
  rw [ENNReal.ofReal_sub _ nn,tsub_le_iff_right]
  apply (energy.trans (lintegral_mono_set cover)).trans
  apply (lintegral_union_le _ _ _).trans
  refine add_le_add le_rfl ?_
  apply le_trans (setLIntegral_mono' (ms.inter mv)
    (g := fun _ => ENNReal.ofReal (T ^ 2)) fun t ht => ENNReal.ofReal_le_ofReal
      (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (top t ht.1) 2))
  rw [setLIntegral_const]
  apply (mul_le_mul_right ((measure_mono inter_subset_right).trans size) _).trans
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal loss

variable {f g w : ℝ → ℝ} {L J x a b T η ε σ : ℝ} {S : Set ℝ}

theorem SampleLine.thin (line : SampleLine f g w S x a b T η ε σ L J) (ps : 0 ≤ σ)
    {V : Set ℝ} {B : ℝ} (mv : MeasurableSet V) (size : volume V ≤ ENNReal.ofReal B)
    (loss : (T / x ^ 12) ^ 2 * B ≤ σ) :
    ENNReal.ofReal (2 * (1 - a) - 5 * σ) ≤ ∫⁻ t in S \ V, ENNReal.ofReal (f t ^ 2) := by
  rw [show 2 * (1 - a) - 5 * σ = 2 * (1 - a) - 4 * σ - σ by ring]
  exact thin_energy line.measurable mv size (fun t _ => line.rate.max_bound t)
    loss ps line.energy

end SquarePacking.WastedSpace.SharpWaste.Spans
