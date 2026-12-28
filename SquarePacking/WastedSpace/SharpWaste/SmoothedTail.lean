module

public import SquarePacking.WastedSpace.SharpWaste.FieldMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The tail of the smoothed vector

The large values of the smoothed tilt lie in the corresponding
tile tail, up to a single exceptional set independent of the cap.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

private theorem tail_cover {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (s : ℝ) :
    volume {z | ∃ i, z ∈ (P.tile i).closedTile ∧ s ≤ (P.tile i).inclination} ≤
      ENNReal.ofReal (P.tiltTail s) := by
  let I := Finset.univ.filter (fun i => s ≤ (P.tile i).inclination)
  apply le_trans (measure_mono (t := ⋃ i ∈ I, (P.tile i).closedTile) ?_)
  · apply (measure_biUnion_finset_le _ _).trans_eq
    simp [I, Packing.tiltTail]
  · rintro z ⟨i, hi, h⟩
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, hi⟩

theorem smoothed_tail_bound :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {s R : ℝ}, 0 < s → s ≤ 1 → P.waste ≤ R → 1 ≤ R * s →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 →
        volume {z | 2 * s ^ 2 ≤ ‖capField P.pinwheelCompletion δ z‖} ≤
          ENNReal.ofReal (C * R ^ 2 / s ^ 3) := by
  obtain ⟨A, ha, tail⟩ := fine_tiltTail_bound
  obtain ⟨B, hb, cap⟩ := packing_cap_estimate
  refine ⟨A + (1 + B), by positivity, ?_⟩
  intro n L P hl s R hs hs' hE hR δ hp hc
  obtain ⟨S, _, size, good⟩ := cap P hl (sq_pos_of_pos hs)
  let U := {z | ∃ i, z ∈ (P.tile i).closedTile ∧ s ^ 2 ≤ (P.tile i).inclination}
  have sub : {z | 2 * s ^ 2 ≤ ‖capField P.pinwheelCompletion δ z‖} ⊆ U ∪ S := by
    intro z hz
    by_cases b : z ∈ S
    · exact Or.inr b
    obtain ⟨⟨i, hi⟩, cmp⟩ := good z b
    have e := (abs_norm_sub_norm_le _ _).trans (cmp i hi hp hc)
    rw [norm_capVector hp hc] at e
    have le : s ^ 2 ≤ (P.pinwheelCompletion i).inclination := by
      change 2 * s ^ 2 ≤ _ at hz
      linarith [(abs_le.mp e).2, min_le_left (P.pinwheelCompletion i).inclination δ]
    cases i with
    | inl i => exact Or.inl ⟨i, hi, le⟩
    | inr j =>
      have zero : (P.pinwheelCompletion (.inr j)).inclination = 0 :=
        gridSquare_inclination (j.1.gridIndex j.2)
      exact False.elim ((sq_pos_of_pos hs).not_ge (le.trans_eq zero))
  apply (measure_mono sub).trans ((measure_union_le _ _).trans
    ((add_le_add (tail_cover P (s ^ 2)) size).trans ?_))
  have hw := P.waste_nonneg hl hl
  have hr := hw.trans hE
  have le : 1 ≤ R := hR.trans (mul_le_of_le_one_right hr hs')
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (by positivity), add_mul, add_mul]
  have sq : P.waste ≤ R ^ 2 := hE.trans (by nlinarith)
  have a := (mul_le_of_le_one_right hw (pow_le_one₀ hs.le hs' (n := 3))).trans sq
  have b := (mul_le_of_le_one_right hw hs').trans sq
  have eq : B * P.waste / s ^ 2 * s ^ 3 = B * (P.waste * s) := by field_simp
  linarith only [a, mul_le_mul_of_nonneg_left b hb.le, eq, tail P hl hE hs hR]

end SquarePacking.WastedSpace.SharpWaste
