module

public import SquarePacking.WastedSpace.SharpWaste.ShortAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Short fits near a center in the tilt band

Use the signed component itself for the slope. Its difference from
the sine of the reference angle includes the quadratic sine error.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

def traceExcess {ι : Type*} (tile : ι → UnitSquare) (δ r α e : ℝ) :=
  shortError (verticalCharacter tile) (signedField tile δ) r (3 * α * e)

theorem short_band {M α : ℝ} (hm : 10 ≤ M) (ha : 0 < α) (ha' : α ≤ 1 / 4) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {e : ℝ}, 0 < e → e ≤ 1 →
      let tile := P.pinwheelCompletion
      ∃ S : Set Point, MeasurableSet S ∧ volume S ≤ ENNReal.ofReal (A * P.waste / e ^ 2) ∧
      ∀ z ∉ S, horizontalFlat tile M e α z →
      ∀ {δ T : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → (T + α) * e ≤ δ / 2 →
        (T + α) ^ 2 * e ≤ α → ‖capField tile δ z‖ ∈ Icc (3 * α * e) (T * e) →
        |‖capField tile δ z‖ - abs (signedField tile δ z)| ≤ 2 * α * e ∧
        (∀ y ∈ rowSpan z.1 (2 * (1 / e)), ‖capField tile δ (y, z.2) - capField tile δ z‖ ≤ α * e) ∧
        ∀ {r : ℝ}, 0 < r → r ≤ 1 / e →
          rowMass (traceExcess tile δ r α e) (2 * (1 / e)) z ≤
            C * r / e * boxWaste tile z (100 * M / e) := by
  obtain ⟨C, A, pc, pa, model⟩ := packing_affine_estimate
  obtain ⟨J, pj, field⟩ := row_fields
  let b := (diskArea 200).toReal
  have nb : 0 ≤ b := ENNReal.toReal_nonneg
  have pm : 0 < M := by linarith
  refine ⟨A * M ^ 2 / α + J * 4 * b / α, 8 * C * M ^ 2 / α, by positivity, by positivity, ?_⟩
  intro n L P hl e pe se tile
  have hd := P.pinwheelCompletion_disjoint hl hl
  have ne := P.waste_nonneg hl hl
  obtain ⟨U, mu, size, fit⟩ := model P hl hm pe se ha ha'
  obtain ⟨iw, mass⟩ := window_density_mass P hl
  change (∫ p, windowDensity tile p) = b * P.waste at mass
  have pr : 0 < 2 * (1 / e) := by positivity
  obtain ⟨ii, total⟩ := row_mass (w := windowDensity tile)
    (continuous_hole_charge _ 200).measurable iw pr
  let W := rowMass (windowDensity tile) (2 * (1 / e))
  let V := {p | α * e ≤ J * W p}
  have cost : volume V ≤ ENNReal.ofReal ((∫ p, J * W p) / (α * e)) :=
    tail_volume (ii.const_mul J) (fun p => mul_nonneg pj.le
      (integral_nonneg fun _ => ENNReal.toReal_nonneg)) (mul_pos ha pe)
  refine ⟨U ∪ toMeasurable volume V, mu.union (measurableSet_toMeasurable ..), ?_, ?_⟩
  · apply (measure_union_le ..).trans
    rw [measure_toMeasurable]
    apply (add_le_add size cost).trans_eq
    unfold W
    rw [integral_const_mul, total, mass, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  intro z out flat δ T hp hs room small band
  have var (y) (hy : y ∈ rowSpan z.1 (2 * (1 / e))) :
      ‖capField tile δ (y, z.2) - capField tile δ z‖ ≤ α * e :=
    (field tile hd hp hs pr z y hy).1.trans
      (le_of_not_ge fun h => out (Or.inr (subset_toMeasurable volume V h)))
  obtain ⟨freq, sig, mag, trace⟩ := fit z (fun h => out (Or.inl h)) le_rfl hp hs
    (by linarith : (T + 3 * α / 3) * e ≤ δ / 2) (Or.inl band)
  let frame := profileFrame tile z M e
  let β := frame.angle
  have diff : |abs β - abs (signedField tile δ z)| ≤ α / 2 * e :=
    (abs_abs_sub_abs_le_abs_sub ..).trans ((abs_sub_comm ..).trans_le sig)
  refine ⟨(abs_sub_le _ |β| _).trans ((add_le_add mag diff).trans
    (by linarith [mul_pos ha pe])), var, ?_⟩
  intro r hr sr
  have bnd : |β| ≤ (T + α) * e := by
    change |‖capField tile δ z‖ - abs β| ≤ α * e at mag
    linarith [(abs_le.mp mag).1, band.2]
  have sin : |Real.sin β - β| ≤ α * e := by
    apply (sine_correction (by linarith [Real.pi_pos] : |β| < Real.pi / 2)).trans
    exact (pow_le_pow_left₀ (abs_nonneg _) bnd 2).trans (by
      rw [mul_pow, sq e, ← mul_assoc]; exact mul_le_mul_of_nonneg_right small pe.le)
  have near (y) (hy : y ∈ rowSpan z.1 (2 * (1 / e))) :
      |signedField tile δ (y, z.2) - Real.sin β| ≤ 3 * α * e := by
    have f : |signedField tile δ (y, z.2) - signedField tile δ z| ≤ α * e :=
      (Complex.abs_re_le_norm _).trans (var y hy)
    have a := (abs_sub_le (signedField tile δ (y, z.2)) (signedField tile δ z) β).trans
      (add_le_add f sig)
    rw [abs_sub_comm] at sin
    exact (abs_sub_le _ β _).trans (by linarith [mul_pos ha pe])
  obtain ⟨b₀, hb⟩ := flat
  obtain ⟨c, hc, tr, _⟩ := trace b₀ hb
  let c' := affinePhase frame c (0, z.2)
  have nc : ‖c'‖ = 1 := (norm_affinePhase ..).trans hc
  have long : r + 2 * (1 / e) ≤ M / e := by
    linarith [show 10 * (1 / e) ≤ M / e by rw [← mul_div_assoc, mul_one]; gcongr]
  apply (short_average (measurable_verticalCharacter hd) (fun p => norm_axialPhase ..)
    hr long near nc).trans
  have eq (x : ℝ) : sectionPhase c' (Real.sin β) x = affinePhase frame c (x, z.2) := by
    unfold c' sectionPhase β
    rw [affinePhase_eq, affinePhase_eq, mul_assoc, ← gridPhase_add]
    simp only [zero_mul, zero_add, add_comm]
  simp_rw [sectionError, eq]
  have tr' := tr z.2 ⟨by linarith [pr], by linarith [pr]⟩ (rowSpan z.1 (M / e)) Subset.rfl
  apply (mul_le_mul_of_nonneg_left ((le_div_iff₀' pe).mpr tr') (by positivity : 0 ≤ 4 * r)).trans_eq
  field_simp
  ring

end SquarePacking.WastedSpace.SharpWaste
