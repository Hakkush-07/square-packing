module

public import SquarePacking.WastedSpace.SharpWaste.RatioArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both phase increments on the same straight columns

At comparison scale e the exceptional width times the allowed height
is at most C times the waste divided by ταe². The vertical flatness
condition is local at the original point and precedes both shifts.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem discard_tall_sections {S : Set Point} (ms : MeasurableSet S) (H : ℝ) :
    ∃ U : Set ℝ, MeasurableSet U ∧ volume U * ENNReal.ofReal H ≤ volume S ∧
      ∀ x ∉ U, volume (Prod.mk x ⁻¹' S) ≤ ENNReal.ofReal H := by
  let U := {x : ℝ | ENNReal.ofReal H ≤ volume (Prod.mk x ⁻¹' S)}
  have mu : MeasurableSet U :=
    measurableSet_le measurable_const (measurable_measure_prodMk_left ms)
  refine ⟨U, mu, ?_, fun x hx => le_of_not_ge hx⟩
  rw [mul_comm, ← setLIntegral_const]
  apply (setLIntegral_mono' (f := fun _ => ENNReal.ofReal H)
    (g := fun x => volume (Prod.mk x ⁻¹' S)) mu (fun _ hx => hx)).trans
  rw [Measure.volume_eq_prod, Measure.prod_apply ms]
  exact setLIntegral_le_lintegral _ _

/-- A finite form of the column ratio estimate on vertically flat centers.
H is an arbitrary height allowance. No choice of a grid or any path
through the tested point enters the conclusion. -/
theorem column_ratio :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {e α δ τ h H : ℝ}, 0 < e → e ≤ 1 → 0 < α → α ≤ 1 / 4 →
      0 < δ → δ ≤ Real.pi / 8 → 0 < τ → τ ≤ 1 → |h| ≤ 1 / e → 0 < H →
      let tile := P.pinwheelCompletion
      ∃ U : Set ℝ, MeasurableSet U ∧
        volume U * ENNReal.ofReal H ≤ ENNReal.ofReal (C * P.waste / (τ * α * e ^ 2)) ∧
        ∀ x ∉ U, ∃ V : Set ℝ, MeasurableSet V ∧ volume V ≤ ENNReal.ofReal H ∧
          ∀ y ∉ V, (x, y) ∈ box 0 L → verticalFlat tile e α (x, y) →
          ∀ {T : ℝ}, (T + α) * e ≤ δ / 2 →
          ‖capField tile δ (x, y)‖ ∈ Icc (3 * α * e) (T * e) →
          ∀ s ∈ ({h, -h} : Set ℝ),
          shiftResidual (horizontalCharacter tile) s (signedField tile δ) (x, y) ≤
            τ + 2 * Real.pi * T ^ 2 * e := by
  obtain ⟨C, hc, bound⟩ := ratio_area
  refine ⟨2 * C, by positivity, ?_⟩
  intro n L P hL e α δ τ h H he he' ha ha' hp hs ht ht' hh _ tile
  obtain ⟨S, ms, bs, plus⟩ := bound P hL he he' ha ha' hp hs ht ht' hh
  obtain ⟨T, mt, bt, minus⟩ := bound P hL he he' ha ha' hp hs ht ht'
    ((abs_neg h).trans_le hh)
  obtain ⟨U, mu, cost, good⟩ := discard_tall_sections (ms.union mt) H
  refine ⟨U, mu, cost.trans ((measure_union_le S T).trans ?_), ?_⟩
  · have hw := P.waste_nonneg hL hL
    apply (add_le_add bs bt).trans_eq
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  intro x hx
  refine ⟨_, (ms.union mt).preimage measurable_prodMk_left, good x hx, ?_⟩
  intro y hy mem flat K room band s hmem
  rcases mem_insert_iff.mp hmem with rfl | hneg
  · exact plus _ mem (fun q => hy (Or.inl q)) flat room band
  · rw [mem_singleton_iff.mp hneg]
    exact minus _ mem (fun q => hy (Or.inr q)) flat room band

end SquarePacking.WastedSpace.SharpWaste
