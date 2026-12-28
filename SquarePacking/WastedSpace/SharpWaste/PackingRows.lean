module

public import SquarePacking.WastedSpace.SharpWaste.TraceCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Row fits with a single integrable budget

Fix a radius and a flatness tolerance. Both the exceptional area
and the integrated charge are uniform in the tilt band, the cap and
the packing. They cost two and one inverse powers of e, respectively.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

def horizontalFlat {ι : Type*} (tile : ι → UnitSquare) (M e α : ℝ) (z : Point) : Prop :=
  ∃ b : ℂ, e ^ 2 * (∫ p in box z (10 * M / e), ‖horizontalCharacter tile p - b‖) ≤ α * M ^ 2

theorem packing_rows {M α : ℝ} (hm : 10 ≤ M) (ha : 0 < α) (ha' : α ≤ 1 / 4) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {e : ℝ}, 0 < e → e ≤ 1 → let tile := P.pinwheelCompletion
      ∃ (S : Set Point) (D : Point → ℝ), MeasurableSet S ∧
        volume S ≤ ENNReal.ofReal (A * P.waste / e ^ 2) ∧ Integrable D ∧
        (∀ z, 0 ≤ D z) ∧ (∫ z, D z) ≤ C * P.waste / e ∧
        ∀ z ∉ S, horizontalFlat tile M e α z →
        ∀ {T δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → (T + α) * e ≤ δ / 2 →
        ‖capField tile δ z‖ ∈ Icc (3 * α * e) (T * e) →
        RowTrace tile z M e T ‖capField tile δ z‖ (D z) := by
  obtain ⟨B, A, hb, hA, rows⟩ := packing_affine_estimate
  obtain ⟨J, hj, caps⟩ := packing_cap_estimate
  obtain ⟨C, hc, mag⟩ := magnitude_cost
  have mp : 0 < M := by linarith
  let W := 2 * B * M ^ 2 / α
  have hw : 0 < W := by unfold W; positivity
  let b := (diskArea 10).toReal
  have nb : 0 ≤ b := ENNReal.toReal_nonneg
  refine ⟨A * M ^ 2 / α + (1 + 2 * J / α), 20 * C * M + W * (200 * M) ^ 2 * b,
    by positivity, by positivity, ?_⟩
  intro n L P hl e he he' tile
  have ne := P.waste_nonneg hl hl
  obtain ⟨S, ms, size, fit⟩ := rows P hl hm he he' ha ha'
  obtain ⟨U, mu, area, cap⟩ := caps P hl (mul_pos (half_pos ha) he)
  obtain ⟨D, ii, nn, mass, est⟩ := mag P hl (show 1 ≤ 20 * M / e from
    (le_div_iff₀ he).mpr (by linarith))
  let Z := fun z => W * e * boxWaste tile z (100 * M / e)
  obtain ⟨iz, nz, total⟩ := integrated_trace_cost P hl he mp hw.le
  refine ⟨S ∪ U, D + Z, ms.union mu, (measure_union_le S U).trans
    ((add_le_add size area).trans ?_), ii.add iz, fun z => add_nonneg (nn z) (nz z), ?_, ?_⟩
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have ee : e ^ 2 ≤ 1 := pow_le_one₀ he.le he'
    calc
      _ = (A * M ^ 2 / α + (e ^ 2 + 2 * J / α * e)) * P.waste / e ^ 2 := by field_simp
      _ ≤ _ := by
        have p : 0 ≤ 2 * J / α := by positivity
        gcongr
        exact mul_le_of_le_one_right p he'
  · rw [integral_add' ii iz, total]
    exact (add_le_add mass le_rfl).trans_eq (by unfold b; ring)
  intro z hz flat T δ hp hs room band
  have room' : (T + 3 * α / 3) * e ≤ δ / 2 := by linarith
  obtain ⟨freq, _, center, model⟩ := fit z (fun h => hz (Or.inl h)) le_rfl hp hs room' (Or.inl band)
  obtain ⟨⟨i, hi⟩, close⟩ := cap z (fun h => hz (Or.inr h))
  have cmp := (abs_norm_sub_norm_le _ _).trans (close i hi hp hs)
  rw [norm_capVector hp hs] at cmp
  have half := (cap_band ha he hs room (tile i) band.1 band.2 (cmp.trans (by linarith))).2.2.1
  have ang : |(profileFrame tile z M e).angle| ≤ Real.pi / 4 := by
    linarith only [(abs_le.mp center).1, band.2, room, hs, Real.pi_pos]
  obtain ⟨u, flat⟩ := flat
  obtain ⟨c, norm, trace, _⟩ := model u flat
  refine trace_of_affine _ ang freq.2 ((est hp hs z i hi half).trans (le_add_of_nonneg_right
    (nz z))) norm ?_
  intro I hi'
  have lo := div_pos mp he
  have h := trace z.2 ⟨by linarith, by linarith⟩ I hi'
  apply le_trans _ (le_add_of_nonneg_left (nn z) : Z z ≤ D z + Z z)
  rw [sq, mul_assoc]
  exact (mul_le_mul_of_nonneg_left h he.le).trans_eq (by unfold Z W; ring)

end SquarePacking.WastedSpace.SharpWaste
