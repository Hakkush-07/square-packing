module

public import SquarePacking.WastedSpace.SharpWaste.PathMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One path budget for both components and the velocity

The start may lie inside the board. Only the local mass on the
specified time interval enters, even if the flow continues beyond it.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem path_tilt :
    ∃ C > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → ∀ d : TransportDirection,
      let v := d.sectionVelocity (capVelocity tile δ)
      let w := windowDensity tile ∘ d.physical
      ∀ {t₀ l r : ℝ} (F : TransverseFlow v t₀), l + 1 ≤ r → t₀ ∈ Icc l r →
      ∀ y, let B := C * labelMass F w l r y
      (∀ t ∈ Icc l r, |F.jacobian t y - 1| ≤ B) ∧
      (B ≤ 1 / 2 → ∀ t ∈ Icc l r, let p := d.physical (F.sectionPath y t)
        let q := d.physical (y, t₀)
        ‖capField tile δ p - capField tile δ q‖ ≤ B ∧
        |capVelocity tile δ p - capVelocity tile δ q| ≤ B ∧
        ∀ i, p ∈ (tile i).closedTile →
          min (tile i).inclination δ ≤ ‖capField tile δ q‖ + B) := by
  obtain ⟨A, ha, grad⟩ := field_gradients
  obtain ⟨J, hj, flow⟩ := packing_flow
  obtain ⟨D, hd', approx⟩ := exists_capField_error
  let C := 2 * (A + 2 * J) + 2 * D
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro ι tile hd δ hp hs d v w t₀ l r F time anchor y B
  obtain ⟨cv, gv, _⟩ := flow tile hd hp hs d
  obtain ⟨_, reg, bound⟩ := field_regular hd hp hs
  have cw : Continuous w := (continuous_hole_charge _ 200).comp d.physical.continuous
  have nw (p) : 0 ≤ w p := ENNReal.toReal_nonneg
  have dd : 2 * δ ≤ 1 := by linarith [Real.pi_le_four]
  have speed (p) : ‖v p‖ ≤ 1 := by
    have n := (bound (d.physical p)).2.trans dd
    cases d <;> simpa [v, TransportDirection.sectionVelocity, TransportDirection.physical] using n
  have vel (p) : |transverseDerivative v p| ≤ J * w p :=
    (gv p).trans (mul_le_mul_of_nonneg_left (wasteAt_le_windowDensity _ _) hj.le)
  let m := labelMass F w l r y
  have nm := labelMass_nonneg F nw l r y
  have jac (t) (ht : t ∈ Icc l r) : |F.jacobian t y - 1| ≤ J * m :=
    path_distortion F cv speed cw nw hj.le vel anchor ht y
  have jb (t) (ht : t ∈ Icc l r) : |F.jacobian t y - 1| ≤ B :=
    (jac t ht).trans (mul_le_mul_of_nonneg_right (by unfold C; linarith) nm)
  refine ⟨jb, ?_⟩
  intro low t ht p q
  have half (u) (hu : u ∈ Icc l r) : 1 / 2 ≤ F.jacobian u y := by
    linarith [(abs_le.mp (jb u hu)).1]
  have hole : wasteAt tile p ≤ 2 * m := path_holes F cv speed time half ht tile d
  have est (f : Point → ℝ) (cf : ContDiff ℝ 1 f) (cap : ∀ p, |f p| ≤ 1)
      (gf : ∀ p, ‖fderiv ℝ f p‖ ≤ A * wasteAt tile p) :
      |f p - f q| ≤ (A + 2 * J) * m := by
    let g := f ∘ d.physical
    have cg : ContDiff ℝ 1 g := cf.comp d.physical.toContinuousLinearEquiv.contDiff
    have rate (z) : ‖fderiv ℝ g z‖ + |transverseDerivative v z| ≤ (A + J) * w z := by
      rw [add_mul]
      exact add_le_add ((d.norm_fderiv_physical cf.differentiable_one z).trans_le
        ((gf _).trans (mul_le_mul_of_nonneg_left (wasteAt_le_windowDensity _ _) ha.le))) (vel z)
    have h : |f p * F.jacobian t y - f q| ≤ (A + J) * m :=
      path_variation F cv speed cg cw nw (by positivity) (fun z => cap _) rate anchor ht y
    have h' : |f p * (F.jacobian t y - 1)| ≤ J * m := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (cap _)).trans (jac t ht)
    rw [show f p - f q = f p * F.jacobian t y - f q - f p * (F.jacobian t y - 1) by ring]
    exact (abs_sub ..).trans ((add_le_add h h').trans_eq (by ring))
  have x := est (signedField tile δ) ((contDiff_signedField tile hd hp).of_le (by simp))
    (fun z => (signed_bound hd hp z).trans (by linarith)) (fun z => (grad tile hd hp hs z).1)
  have cross (u : UnitSquare) : |crossCap δ u| ≤ δ :=
    (Complex.abs_im_le_norm (capVector δ u)).trans ((norm_capVector hp hs u).trans_le
      (min_le_right ..))
  obtain ⟨cc, bc⟩ := smoothComponent_regular hd hp.le cross
  have h := est (smoothComponent tile (crossCap δ)) (cc.of_le (by simp))
    (fun z => (bc z).trans (by linarith)) (fun z => (grad tile hd hp hs z).2.1)
  have z := est (capVelocity tile δ) (reg.of_le (by simp))
    (fun z => (bound z).2.trans dd) (fun z => (grad tile hd hp hs z).2.2)
  have step := (Complex.norm_le_abs_re_add_abs_im (capField tile δ p - capField tile δ q)).trans
    (add_le_add x h)
  change 0 ≤ m at nm
  have eq : B = 2 * (A + 2 * J) * m + 2 * D * m := by change C * m = _; unfold C; ring
  refine ⟨step.trans (by linarith [mul_nonneg hd'.le nm]), z.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by unfold C; linarith) nm
  intro i hi
  have e := (abs_norm_sub_norm_le _ _).trans ((approx tile hd hp hs i _ hi).trans
    (mul_le_mul_of_nonneg_left hole hd'.le))
  rw [norm_capVector hp hs] at e
  linarith only [eq, step, (abs_le.mp e).1,
    norm_sub_norm_le (capField tile δ p) (capField tile δ q)]

end SquarePacking.WastedSpace.SharpWaste
