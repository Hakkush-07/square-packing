module

public import SquarePacking.WastedSpace.SharpWaste.ShortTraces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Separation of an eligible row from transverse paths

A nearby regular transverse path supplies a second flat character
on the inner square. The simultaneous flatness obstruction rules
this out outside an area controlled by the waste.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

def phaseFlat {ι : Type*} (tile : ι → UnitSquare) (d : TransportDirection)
    (M e α : ℝ) (z : Point) : Prop :=
  ∃ c : ℂ, e ^ 2 * (∫ p in box z (10 * M / e), ‖character tile d p - c‖) ≤ α * M ^ 2

theorem no_crossing {M α : ℝ} (hm : 10 ≤ M) (ha : 0 < α) (ha' : α ≤ 1 / 4) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {e : ℝ}, 0 < e → e ≤ 1 →
      let tile := P.pinwheelCompletion
      ∃ S : Set Point, MeasurableSet S ∧ volume S ≤ ENNReal.ofReal (C * P.waste / e ^ 2) ∧
        ∀ z ∉ S, horizontalFlat tile M e α z →
        ∀ {T δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → (T + α) * e ≤ δ / 2 →
          ‖capField tile δ z‖ ∈ Icc (3 * α * e) (T * e) →
          ∀ p ∈ box z (M / e), ¬phaseFlat tile .vertical M e α p := by
  obtain ⟨A, C, pa, pc, sep⟩ := packing_phase_separation
  have pm : 0 < M := by linarith
  let D := C * M * (200 * M) ^ 2 * (diskArea 10).toReal / α ^ 2
  have nd : 0 ≤ D := by unfold D; positivity
  refine ⟨A * M ^ 2 / α + D, by positivity, ?_⟩
  intro n L P hl e pe se tile
  have he := P.waste_nonneg hl hl
  obtain ⟨S, ms, size, test⟩ := sep P hl hm pe se ha ha'
  have vol : volume (⋃ i, (tile i).closedTile)ᶜ = ENNReal.ofReal P.waste :=
    P.volume_pinwheelCompletion_uncovered hl
  obtain ⟨ii, mass⟩ := integral_boxWaste tile (vol.trans_ne ENNReal.ofReal_ne_top)
    (show 0 ≤ 100 * M / e by positivity)
  rw [vol, ENNReal.toReal_ofReal he] at mass
  let V := {z | α ^ 2 ≤ C * M * boxWaste tile z (100 * M / e)}
  have cost : volume V ≤ ENNReal.ofReal (D * P.waste / e ^ 2) := by
    apply (tail_volume (ii.const_mul (C * M))
      (fun _ => mul_nonneg (by positivity) (boxWaste_nonneg ..)) (sq_pos_of_pos ha)).trans_eq
    rw [integral_const_mul, mass]
    unfold D
    congr 1
    field_simp
    ring
  refine ⟨S ∪ toMeasurable volume V, ms.union (measurableSet_toMeasurable ..), ?_, ?_⟩
  · apply (measure_union_le ..).trans
    rw [measure_toMeasurable]
    apply (add_le_add size cost).trans_eq
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
  intro z out flat T δ hp hs room band p near bad
  obtain ⟨b, hb⟩ := flat
  obtain ⟨c, hc⟩ := bad
  apply out
  right
  apply subset_toMeasurable volume V
  apply test z (fun h => out (Or.inl h)) le_rfl hp hs (by linarith : (T + 3 * α / 3) * e ≤ δ / 2)
    (Or.inl band) b c hb
  have sub : box z (M / e) ⊆ box p (10 * M / e) := (box_overlap (mem_box_symm near)).trans
    (box_mono _ (by rw [← add_div]; gcongr; linarith))
  apply le_trans _ hc
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set
    (integrableOn_vertical_distance (P.pinwheelCompletion_disjoint hl hl) _ _ _)
    (ae_of_all _ fun _ => norm_nonneg _) (Filter.Eventually.of_forall sub)) (sq_nonneg _)

end SquarePacking.WastedSpace.SharpWaste
