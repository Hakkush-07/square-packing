module

public import SquarePacking.WastedSpace.SharpWaste.FieldBounds
public import SquarePacking.WastedSpace.SharpWaste.FineMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Moments of the smoothed tilt and velocity

Bounds hold uniformly in the cap and in the two splitting scales.
The second estimate caps g before squaring, so it also controls
the energy on the sublevel set.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {n : ℕ} {L : ℝ}

private theorem cap_sq {x y u d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (hd : 0 ≤ d) (h : x ≤ y + d) :
    min x u ^ 2 ≤ min y u ^ 2 + 2 * u * d := by
  have m : min x u - min y u ≤ d := by
    rcases le_total y u with l | l
    · rw [min_eq_left l]
      linarith [min_le_left x u]
    · rw [min_eq_right l]
      linarith [min_le_right x u]
  have up : min x u + min y u ≤ 2 * u := by linarith [min_le_right x u, min_le_right y u]
  have diff := mul_le_mul m up (add_nonneg (le_min hx hu) (le_min hy hu)) hd
  linarith

theorem smoothed_moment_bound :
    ∃ A B C : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧
      ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {R δ : ℝ}, P.waste ≤ R → 0 < R → 0 < δ → δ ≤ Real.pi / 8 →
      let g := fun z => ‖capField P.pinwheelCompletion δ z‖
      let f := capVelocity P.pinwheelCompletion δ
      Integrable (fun z => g z + |f z|) ∧
      (∀ {t : ℝ}, 0 < t → 1 ≤ R * t →
        (∫ z, g z + |f z|) ≤ 5 * (n * t ^ 2 + A * R ^ 2 / t) + 2 * C * P.waste) ∧
      ∀ {s : ℝ}, 0 < s →
        Integrable (fun z => min (g z) (s ^ 2) ^ 2) ∧
        (∫ z, min (g z) (s ^ 2) ^ 2) ≤
          16 * n / R ^ 4 + B * R ^ 2 * s + 2 * s ^ 2 * C * P.waste := by
  obtain ⟨C, hc, field⟩ := field_majorant
  obtain ⟨A, ha, first⟩ := inclination_sum_bound
  obtain ⟨B, hb, second⟩ := capped_energy_bound
  refine ⟨A, B, C, ha, hb, hc, ?_⟩
  intro n L P hl R δ he hr hp hs g f
  obtain ⟨D, id, nd, cost, cmp⟩ := field P hl
  obtain ⟨cg, cf, _⟩ := field_regular (P.pinwheelCompletion_disjoint hl hl) hp hs
  let w := fun i => (P.tile i).inclination
  let a := P.weightDensity w
  have le : cappedTilt P δ ≤ a := P.weightDensity_mono (fun i => min_le_left _ _)
  have gn (z) : g z ≤ a z + D z := by
    have h : g z - cappedTilt P δ z ≤ D z := (abs_le.mp (cmp hp hs z).1).2
    linarith only [h, le z]
  have b (z) : g z + |f z| ≤ 5 * a z + 2 * D z := by
    have h : |f z| ≤ 4 * cappedTilt P δ z + D z := (cmp hp hs z).2
    linarith only [h, gn z, le z]
  have ia : Integrable a := P.integrable_weightDensity w
  have ic : Integrable (fun z => 5 * a z + 2 * D z) := (ia.const_mul 5).add (id.const_mul 2)
  have ix : Integrable (fun z => g z + |f z|) := ic.mono'
    (cg.norm.add cf.continuous.abs).aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (abs_nonneg _))]; exact b p)
  refine ⟨ix, ?_, ?_⟩
  · intro t ht hsize
    apply (integral_mono ix ic b).trans
    rw [integral_add (ia.const_mul _) (id.const_mul _), integral_const_mul, integral_const_mul]
    unfold a
    rw [P.integral_weightDensity, mul_assoc (2 : ℝ) C]
    exact add_le_add (mul_le_mul_of_nonneg_left (first P hl he ht hsize) (by norm_num))
      (mul_le_mul_of_nonneg_left cost (by norm_num))
  intro s ht
  let v := fun i => min (P.tile i).inclination (s ^ 2) ^ 2
  have b₂ (z) : min (g z) (s ^ 2) ^ 2 ≤ P.weightDensity v z + 2 * s ^ 2 * D z := by
    have an := (cappedTilt_mem P hp.le z).1.trans (le z)
    have h := cap_sq (show 0 ≤ g z from norm_nonneg _) an (sq_nonneg s) (nd z) (gn z)
    have eq : P.weightDensity v z = min (a z) (s ^ 2) ^ 2 := by
      unfold a
      by_cases h : ∃ i, z ∈ (P.tile i).openTile
      · obtain ⟨i, hi⟩ := h
        rw [P.weightDensity_of_mem _ hi, P.weightDensity_of_mem _ hi]
      · rw [P.weightDensity_of_outside _ (not_exists.mp h),
          P.weightDensity_of_outside _ (not_exists.mp h), min_eq_left (sq_nonneg s)]
        norm_num
    rw [eq]
    exact h
  have iv := P.integrable_weightDensity v
  have ik : Integrable (fun z => P.weightDensity v z + 2 * s ^ 2 * D z) :=
    iv.add (id.const_mul _)
  have iy : Integrable (fun z => min (g z) (s ^ 2) ^ 2) :=
    ik.mono' ((cg.norm.min continuous_const).pow 2).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact b₂ z)
  refine ⟨iy, (integral_mono iy ik b₂).trans ?_⟩
  rw [integral_add iv (id.const_mul _), integral_const_mul, P.integral_weightDensity, mul_assoc _ C]
  exact add_le_add (second P hl he hr ht) (mul_le_mul_of_nonneg_left cost (by positivity))

end SquarePacking.WastedSpace.SharpWaste
