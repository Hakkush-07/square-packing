module

public import SquarePacking.WastedSpace.SharpWaste.ComponentMaximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From one section to every tile in a moving window

Keep both components of the tilt until the last step. A small signed
coordinate alone would not rule out a large inclination on the return
arc of the cap.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

def anchorTilt {ι : Type*} (tile : ι → UnitSquare) (δ : ℝ) (d : TransportDirection)
    (a b t : ℝ) := ∫ x in Icc a b, ‖capField tile δ (d.physical (x, t))‖

theorem window_tilt :
    ∃ C > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → ∀ d : TransportDirection,
      let v := d.sectionVelocity (capVelocity tile δ)
      ∀ {t₀ a b l r : ℝ} (F : TransverseFlow v t₀), a ≤ b → l + 2 ≤ r →
      t₀ ∈ Icc l r → (∀ t ∈ Icc l r, F.position t a + 3 ≤ F.position t b) →
      let B := Restart.swept F (windowDensity tile ∘ d.physical) a b l r
      let D := 2 * anchorTilt tile δ d a b t₀ + C * B
      ∀ z ∈ sweptRegion F a b l r, ‖capField tile δ (d.physical z)‖ ≤ D ∧
        ∀ i, z ∈ (d.sectionTile (tile i)).closedTile → min (tile i).inclination δ ≤ D := by
  obtain ⟨A, ha, grad⟩ := field_gradients
  obtain ⟨J, hj, flow⟩ := packing_flow
  obtain ⟨E, he, approx⟩ := exists_capField_error
  refine ⟨2 * (3 * A + J) + E, by positivity, ?_⟩
  intro ι tile hd δ hp hs d v t₀ a b l r F ab time anchor wide B D z hz
  let w := windowDensity tile ∘ d.physical
  have cw : Continuous w := (continuous_hole_charge _ 200).comp d.physical.continuous
  have nb : 0 ≤ B := swept_nonneg F (fun _ => ENNReal.toReal_nonneg) a b
    (anchor.1.trans anchor.2)
  obtain ⟨cv, gv, _⟩ := flow tile hd hp hs d
  obtain ⟨cm, _, bound⟩ := field_regular hd hp hs
  have dd : 2 * δ ≤ 1 := by linarith [Real.pi_le_four]
  have speed (p) : ‖v p‖ ≤ 1 := by
    have n := (bound (d.physical p)).2.trans dd
    cases d <;> simpa [v, TransportDirection.sectionVelocity, TransportDirection.physical] using n
  have cost (p) (h : p ∈ sweptRegion F a b l r) : wasteAt tile (d.physical p) ≤ B :=
    waste_in_window F speed hd d ab time wide h
  have est (f : Point → ℝ) (reg : ContDiff ℝ 1 f)
      (size : ∀ p, |f p| ≤ ‖capField tile δ p‖)
      (gf : ∀ p, ‖fderiv ℝ f p‖ ≤ A * wasteAt tile p) :
      |f (d.physical z)| ≤ anchorTilt tile δ d a b t₀ + (3 * A + J) * B := by
    apply (component_maximum F cv speed d anchor wide reg cw
      (fun p => (size p).trans ((bound p).1.trans dd))
      (fun p => (gf _).trans (mul_le_mul_of_nonneg_left (wasteAt_le_windowDensity _ _) ha.le))
      (fun p => (gv _).trans (mul_le_mul_of_nonneg_left (wasteAt_le_windowDensity _ _) hj.le))
      (fun p h => (gf _).trans (mul_le_mul_of_nonneg_left (cost p h) ha.le)) hz).trans
    apply add_le_add _ le_rfl
    have c : Continuous (fun x => d.physical (x, t₀)) :=
      d.physical.continuous.comp (continuous_id'.prodMk continuous_const)
    exact integral_mono (reg.continuous.comp c).abs.integrableOn_Icc
      (cm.comp c).norm.integrableOn_Icc (fun _ => size _)
  have x := est (signedField tile δ) ((contDiff_signedField tile hd hp).of_le (by simp))
    (fun p => Complex.abs_re_le_norm (capField tile δ p)) (fun p => (grad tile hd hp hs p).1)
  have cross (q : UnitSquare) : |crossCap δ q| ≤ δ :=
    (Complex.abs_im_le_norm (capVector δ q)).trans ((norm_capVector hp hs q).trans_le
      (min_le_right ..))
  have y := est (smoothComponent tile (crossCap δ))
    ((smoothComponent_regular hd hp.le cross).1.of_le (by simp))
    (fun p => Complex.abs_im_le_norm (capField tile δ p)) (fun p => (grad tile hd hp hs p).2.1)
  have h := (Complex.norm_le_abs_re_add_abs_im (capField tile δ (d.physical z))).trans
    (add_le_add x y)
  unfold D
  refine ⟨by linarith only [h, mul_nonneg he.le nb], ?_⟩
  intro i hi
  rw [d.closedTile_sectionTile] at hi
  have e := (abs_norm_sub_norm_le _ _).trans ((approx tile hd hp hs i _ hi).trans
    (mul_le_mul_of_nonneg_left (cost z hz) he.le))
  rw [norm_capVector hp hs] at e
  linarith only [h, (abs_le.mp e).1]

end SquarePacking.WastedSpace.SharpWaste
