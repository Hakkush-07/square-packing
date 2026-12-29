module

public import SquarePacking.Deficiency.PhysicalWindows.Distortion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tilt mass between any two sections

The Jacobian is absorbed before summing over the initial labels.
Large label costs use only the boundedness of the field. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.PhysicalWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ} {Q : Tube tile δ}

def massAt (Q : Tube tile δ) (t : ℝ) :=
  anchorTilt tile δ Q.d (Q.F.position t Q.a) (Q.F.position t Q.b) t

theorem mass_change :
    ∃ C > (0 : ℝ), ∀ {ι : Type} {tile : ι → UnitSquare} {δ : ℝ} (Q : Tube tile δ),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      0 < δ → δ ≤ Real.pi / 8 → Q.l + 1 ≤ Q.r → Q.anchor ∈ Icc Q.l Q.r →
      ∀ t ∈ Icc Q.l Q.r,
        |massAt Q t - anchorTilt tile δ Q.d Q.a Q.b Q.anchor| ≤ C * Q.budget := by
  obtain ⟨C, pc, move⟩ := path_tilt
  obtain ⟨_, _, flow⟩ := packing_flow
  refine ⟨5 * C, by positivity, ?_⟩
  intro ι tile δ Q hd hp hs time anchor t ht
  have cv := (flow tile hd hp hs Q.d).1
  let w := windowDensity tile ∘ Q.d.physical
  let g := fun p => capField tile δ (Q.d.physical p)
  have cw : Continuous w := (continuous_hole_charge _ 200).comp Q.d.physical.continuous
  have cg : Continuous g := (field_regular hd hp hs).1.comp Q.d.physical.continuous
  have cap (p) : ‖g p‖ ≤ 1 :=
    ((field_regular hd hp hs).2.2 _).1.trans (by linarith [Real.pi_le_four])
  obtain ⟨il, eq⟩ := label_mass Q.F cv cw Q.a Q.b (anchor.1.trans anchor.2)
  let F := fun y => Q.F.jacobian t y * ‖g (Q.F.position t y, t)‖
  let G := fun y => ‖g (y, Q.anchor)‖
  have cf : Continuous F :=
    ((Q.F.continuous_jacobian cv).comp (continuous_const.prodMk continuous_id')).mul
      (cg.comp ((Q.F.continuous_position.comp (continuous_const.prodMk continuous_id')).prodMk
        continuous_const)).norm
  have ci : Continuous G := (cg.comp (continuous_id'.prodMk continuous_const)).norm
  have mass : massAt Q t = ∫ y in Icc Q.a Q.b, F y := by
    unfold massAt anchorTilt
    rw [← section_image Q.F]
    have der (y) (_ : y ∈ Icc Q.a Q.b) :=
      (Q.F.hasDerivAt_position cv t y).hasDerivWithinAt (s := Icc Q.a Q.b)
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Icc der
      (Q.F.bijective t).injective.injOn]
    exact integral_congr_ae (ae_of_all _ fun y => by
      simp only [smul_eq_mul, abs_of_pos (Q.F.jacobian_pos _ _), F, g])
  change |massAt Q t - ∫ y in Icc Q.a Q.b, G y| ≤ 5 * C * Restart.swept Q.F w Q.a Q.b Q.l Q.r
  rw [mass, ← integral_sub cf.integrableOn_Icc ci.integrableOn_Icc,
    ← eq, ← integral_const_mul, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (il.const_mul _)
  apply ae_of_all
  intro y
  let z := (Q.F.position t y, t)
  let a := (y, Q.anchor)
  let m := C * labelMass Q.F w Q.l Q.r y
  obtain ⟨jac, val⟩ := move tile hd hp hs Q.d Q.F time anchor y
  have diff : ‖g z - g a‖ ≤ 4 * m := by
    by_cases good : m ≤ 1 / 2
    · have h : ‖g z - g a‖ ≤ m := (val good t ht).1
      linarith [norm_nonneg (g z - g a)]
    exact (norm_sub_le ..).trans (by linarith [cap z, cap a])
  have ch : |(Q.F.jacobian t y - 1) * ‖g z‖| ≤ m := by
    rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (cap z)).trans (jac t ht)
  rw [Real.norm_eq_abs]
  change |Q.F.jacobian t y * ‖g z‖ - ‖g a‖| ≤ _
  rw [show Q.F.jacobian t y * ‖g z‖ - ‖g a‖ =
    (Q.F.jacobian t y - 1) * ‖g z‖ + (‖g z‖ - ‖g a‖) by ring]
  exact (abs_add_le ..).trans ((add_le_add ch ((abs_norm_sub_norm_le ..).trans diff)).trans_eq
    (by unfold m; ring))

end SquarePacking.Deficiency.PhysicalWindows
