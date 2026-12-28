module

public import SquarePacking.WastedSpace.SharpWaste.LocalRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite packing estimates for a vertical shift

The same exceptional set works for every cap, upper band edge,
vertical comparison constant and displacement with |h| ≤ 1/e.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

/-- The vertical character is flat on a fixed multiple of the comparison square. -/
def verticalFlat {ι : Type*} (tile : ι → UnitSquare) (e α : ℝ) (z : Point) : Prop :=
  ∃ b : ℂ, e ^ 2 * (∫ p in box z (100 / e), ‖verticalCharacter tile p - b‖) ≤ α * 10 ^ 2

theorem ratio_band :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {e α : ℝ}, 0 < e → e ≤ 1 → 0 < α → α ≤ 1 / 4 →
      let tile := P.pinwheelCompletion
      ∃ S : Set Point, MeasurableSet S ∧ volume S ≤ ENNReal.ofReal (D * P.waste / (α * e ^ 2)) ∧
        ∀ z ∉ S, verticalFlat tile e α z → ∀ {T δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 →
        (T + α) * e ≤ δ / 2 → ‖capField tile δ z‖ ∈ Icc (3 * α * e) (T * e) →
        ∀ {h : ℝ}, |h| ≤ 1 / e →
        e ^ 2 * (∫ p in box z (2 * (1 / e)), sineResidual tile δ h p) ≤
          C / α * boxWaste tile z (1000 / e) := by
  obtain ⟨A, ε, ha, hε, ref⟩ := packing_reference_estimate
  obtain ⟨B, hb, smoothed⟩ := packing_cap_estimate
  obtain ⟨C, τ, hc, ht, model⟩ := local_column_model
  obtain ⟨J, hj, sine⟩ := local_sine_error
  let η := min ε τ
  have hη : 0 < η := lt_min hε ht
  let D := (A * (1 / η + 2) + (1 + 2 * B)) * 10 ^ 2
  let F := 12000 * C + 2 * Real.pi * (J + A * 10)
  refine ⟨F, D, by unfold F; positivity, by unfold D; positivity, ?_⟩
  intro n L P hL e α he he' hα hα' tile
  have hd := P.pinwheelCompletion_disjoint hL hL
  have hsmall := (mul_le_of_le_one_right hη.le
    (by linarith : α ≤ 1)).trans (min_le_left ε τ)
  have hm : (10 : ℝ) ≤ 10 := le_rfl
  obtain ⟨S, ms, size, good⟩ := ref P hL hm he he' (mul_pos hη hα) hsmall (half_pos hα)
  obtain ⟨U, mu, cost, keep⟩ := smoothed P hL (mul_pos (half_pos hα) he)
  refine ⟨S ∪ U, ms.union mu, (measure_union_le _ _).trans ((add_le_add size cost).trans ?_), ?_⟩
  · have hw := P.waste_nonneg hL hL
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (affine_exception_cost ha hb hη hm he he' hα hα' hw)
  intro z hz flat T δ hp hs room band h hh
  obtain ⟨low, center⟩ := good z (fun x => hz (Or.inl x))
  obtain ⟨⟨i, hi⟩, cap⟩ := keep z (fun x => hz (Or.inr x))
  have cmp := (abs_norm_sub_norm_le _ _).trans (cap i hi hp hs)
  rw [norm_capVector hp hs] at cmp
  obtain ⟨lo, up, _, small⟩ := cap_band hα he hs room (tile i) band.1 band.2
    (cmp.trans_eq (by ring))
  obtain ⟨raw, _, near, moment⟩ := center i hi small
  let frame := profileFrame tile z 10 e
  let β := frame.angle
  let K := boxWaste tile z (1000 / e)
  have k0 : 0 ≤ K := boxWaste_nonneg ..
  have step : |(tile i).signedAngle - β| ≤ α * e / 2 := raw.trans_eq (by ring)
  have freq := (reference_sine_band hα he (tile i) lo up small step).1
  have beta : |β| ≤ δ := by
    have le := (abs_abs_sub_abs_le_abs_sub _ _).trans step
    rw [UnitSquare.abs_signedAngle] at le
    linarith [(abs_le.mp le).1]
  obtain ⟨b, flat⟩ := flat
  rw [show (100 : ℝ) * 10 = 1000 by norm_num] at low moment
  have k := low.trans (mul_le_mul_of_nonneg_right (min_le_right ε τ) hα.le)
  have eq : (10 : ℝ) * 10 = 100 := by norm_num
  rw [← eq] at flat
  obtain ⟨c, _, fit⟩ := model tile hd z hm he he' hα hα'
    (by rw [show (100 : ℝ) * 10 = 1000 by norm_num]; exact k) i hi small freq b flat
  let r := 2 * (1 / e)
  have sub : r ≤ 20 * 10 / e := by unfold r; field_simp; norm_num
  have room' : r + 1 ≤ 1000 / e := by unfold r; field_simp; linarith
  have err := sine tile hd z room' hp hs beta he he' (fun j meet => near j
    (meet.mono (inter_subset_inter (box_mono _ (by linarith)) Subset.rfl)))
  have a := setIntegral_mono_set (integrableOn_angleError hd β z (20 * 10 / e)).1
    (ae_of_all _ (angleError_nonneg hd β)) (Filter.Eventually.of_forall (box_mono z sub))
  have m : e * (∫ p in box z r, angleError tile β p) ≤ A * 10 * K :=
    (mul_le_mul_of_nonneg_left a he.le).trans ((le_add_of_nonneg_right
      (integral_nonneg fun _ => sq_nonneg _)).trans moment)
  have angle := err.trans (add_le_add le_rfl m)
  have result := local_ratio_bound hd frame c hp he hh fit angle
  rw [show (100 : ℝ) * 10 = 1000 by norm_num] at result
  apply result.trans
  have part : (J * K + A * 10 * K) * α ≤ (J + A * 10) * K :=
    (mul_le_of_le_one_right (by positivity) (by linarith)).trans_eq (by ring)
  change 2 * (6 * 10 * (C * 10 ^ 2 * K / α)) + 2 * Real.pi * (J * K + A * 10 * K) ≤ F / α * K
  unfold F
  field_simp
  linarith only [mul_le_mul_of_nonneg_left part Real.pi_pos.le]

end SquarePacking.WastedSpace.SharpWaste
