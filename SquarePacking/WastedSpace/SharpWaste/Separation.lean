module

public import SquarePacking.WastedSpace.SharpWaste.PackingAffine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous flatness forces a local waste cost

Translate within the smaller square. After a transverse displacement
through α turns the affine model has moved a definite distance from
itself, independently of the constant phase and longitudinal coordinate.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem affine_separation (frame : UnitSquare) {R α : ℝ} (hr : 0 < R)
    (ha : 0 < α) (ha' : α ≤ 1 / 4) (freq : α ≤ R / 2 * |Real.sin frame.angle|)
    (b : ℂ) {c : ℂ} (hc : ‖c‖ = 1) :
    2 * α * R ^ 2 ≤ ∫ p in box frame.center R, ‖affinePhase frame c p - b‖ := by
  let t := α / Real.sin frame.angle
  have sn : 0 < |Real.sin frame.angle| := pos_of_mul_pos_right (ha.trans_le freq) (by positivity)
  have ht : |t| ≤ R / 2 := by
    unfold t
    rw [abs_div, abs_of_pos ha, div_le_iff₀ sn]
    exact freq
  have co : Continuous (affinePhase frame c) :=
    (continuous_gridPhase.comp (continuous_snd.sub frame.continuous_coord.snd)).mul continuous_const
  rw [integral_box_translate]
  apply translate_separation hr.le ht
    (((co.comp (continuous_const.add continuous_id')).sub continuous_const).norm)
    (fun _ => norm_nonneg _)
  intro p
  let u := frame.center + p
  let v := frame.center + ((t, (0 : ℝ)) + p)
  have shift : affinePhase frame c v = gridPhase α * affinePhase frame c u := by
    have eq : v.2 - (frame.coord v).2 = α + (u.2 - (frame.coord u).2) := by
      have step : t * Real.sin frame.angle = α := div_mul_cancel₀ _ (abs_pos.mp sn)
      simp only [UnitSquare.coord, u, v, Prod.fst_add, Prod.snd_add]
      linarith only [step]
    rw [affinePhase, affinePhase, eq, gridPhase_add, mul_assoc]
  have zero : round α = 0 := round_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  have h := (boundaryPhaseDefect_bounds α).1
  rw [integerDistance, zero, Int.cast_zero, sub_zero, abs_of_pos ha] at h
  have gap : ‖affinePhase frame c u - affinePhase frame c v‖ = boundaryPhaseDefect α := by
    rw [norm_sub_rev, shift, ← sub_one_mul, norm_mul, norm_affinePhase, hc, mul_one]
    rfl
  exact (h.trans_eq gap.symm).trans ((norm_sub_le_norm_sub_add_norm_sub _ b _).trans_eq
    (by rw [norm_sub_rev b]; rfl))

variable {ι : Type*} {tile : ι → UnitSquare}

theorem measurable_verticalCharacter (hd : Pairwise fun i j =>
    Disjoint (tile i).openTile (tile j).openTile) : Measurable (verticalCharacter tile) :=
  measurable_axialPhase (by
    simpa only [Function.comp_apply, UnitSquare.openTile_canonical] using hd)

theorem integrableOn_vertical_distance (hd : Pairwise fun i j =>
    Disjoint (tile i).openTile (tile j).openTile) (z : Point) (R : ℝ) (b : ℂ) :
    IntegrableOn (fun p => ‖verticalCharacter tile p - b‖) (box z R) := by
  apply (integrableOn_const (C := 1 + ‖b‖) (compact_box _ _).measure_ne_top).mono'
    ((measurable_verticalCharacter hd).sub measurable_const).norm.aestronglyMeasurable
  exact ae_of_all _ fun p => by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le ..).trans_eq (by rw [verticalCharacter, norm_axialPhase])

theorem affine_flat_cost (hd : Pairwise fun i j =>
    Disjoint (tile i).openTile (tile j).openTile) (frame : UnitSquare)
    {M e α : ℝ} (hm : 10 ≤ M) (he : 0 < e) (ha : 0 < α) (ha' : α ≤ 1 / 4)
    (freq : α * e ≤ |Real.sin frame.angle|) (b : ℂ)
    (flat : e ^ 2 * (∫ p in box frame.center (M / e), ‖verticalCharacter tile p - b‖) ≤ α * M ^ 2)
    {c : ℂ} (hc : ‖c‖ = 1) :
    α * M ^ 2 ≤ e ^ 2 * (∫ p in box frame.center (M / e), affineError tile frame c p) := by
  have m : 0 < M := by linarith
  have band : α ≤ M / e / 2 * |Real.sin frame.angle| := by
    apply le_trans _ (mul_le_mul_of_nonneg_left freq (by positivity : 0 ≤ M / e / 2))
    rw [show M / e / 2 * (α * e) = M / 2 * α by field_simp]
    exact le_mul_of_one_le_left ha.le (by linarith)
  have i := integrableOn_affineError hd frame c (M / e)
  have j := integrableOn_vertical_distance hd frame.center (M / e) b
  have cmp := (affine_separation frame (by positivity) ha ha' band b hc).trans
    (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (i.add j)
      (ae_of_all _ fun p =>
        (norm_sub_le_norm_sub_add_norm_sub _ (verticalCharacter tile p) _).trans_eq
          (by rw [norm_sub_rev _ (verticalCharacter tile p)]; rfl)))
  simp only [Pi.add_apply, integral_add i j] at cmp
  have h := mul_le_mul_of_nonneg_left cmp (sq_nonneg e)
  rw [show e ^ 2 * (2 * α * (M / e) ^ 2) = 2 * α * M ^ 2 by field_simp, mul_add] at h
  linarith

end SquarePacking.WastedSpace.SharpWaste
