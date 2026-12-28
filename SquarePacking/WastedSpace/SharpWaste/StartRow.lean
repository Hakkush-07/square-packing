module

public import SquarePacking.WastedSpace.SharpWaste.RowVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A bound at every point on a short starting row

Both components and the velocity vary by the integrated local
waste on the row. The center comparison pays only once for the
difference between the smoothed norm and the tile angle.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem row_fields :
    ∃ C > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 →
      ∀ {R : ℝ}, 0 < R → ∀ p y, y ∈ rowSpan p.1 R →
      let h := C * rowMass (windowDensity tile) R p
      ‖capField tile δ (y, p.2) - capField tile δ p‖ ≤ h ∧
        |capVelocity tile δ (y, p.2) - capVelocity tile δ p| ≤ h := by
  obtain ⟨A, ha, grad⟩ := field_gradients
  refine ⟨4 * A, by positivity, ?_⟩
  intro ι tile hd δ hp hs R pr p y hy h
  have cw : Continuous (windowDensity tile) := continuous_hole_charge _ 200
  have var (f : Point → ℝ) (cf : ContDiff ℝ 1 f)
      (gf : ∀ z, ‖fderiv ℝ f z‖ ≤ A * wasteAt tile z) :
      |f (y, p.2) - f p| ≤ 2 * A * rowMass (windowDensity tile) R p :=
    row_variation cf cw (fun z => (gf z).trans (mul_le_mul_of_nonneg_left
      (wasteAt_le_windowDensity _ _) ha.le)) pr hy
  have cross (u : UnitSquare) : |crossCap δ u| ≤ δ :=
    (Complex.abs_im_le_norm (capVector δ u)).trans ((norm_capVector hp hs u).trans_le
      (min_le_right ..))
  have x := var _ ((contDiff_signedField tile hd hp).of_le (by simp))
    (fun z => (grad tile hd hp hs z).1)
  have b := var _ ((smoothComponent_regular hd hp.le cross).1.of_le (by simp))
    (fun z => (grad tile hd hp hs z).2.1)
  have z := var _ ((field_regular hd hp hs).2.1.of_le (by simp))
    (fun z => (grad tile hd hp hs z).2.2)
  refine ⟨(Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add x b).trans_eq ?_),
    z.trans (mul_le_mul_of_nonneg_right (by linarith)
      (integral_nonneg fun _ => ENNReal.toReal_nonneg))⟩
  unfold h
  ring

theorem start_row :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {δ e : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → 0 < e → e ≤ 1 →
      let tile := P.pinwheelCompletion
      ∃ U : Set Point, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (C * P.waste / e ^ 2) ∧
      ∀ p ∉ U, ∀ {T : ℝ}, ‖capField tile δ p‖ ≤ T * e → ∀ y ∈ rowSpan p.1 (1 / e),
        ‖capField tile δ (y, p.2)‖ ≤ (T + 1) * e ∧
          |capVelocity tile δ (y, p.2)| ≤ (4 * T + 1) * e := by
  obtain ⟨A, ha, field⟩ := field_majorant
  obtain ⟨J, hj, osc⟩ := row_fields
  let K := (diskArea 200).toReal
  refine ⟨5 * A + 2 * J * K, by unfold K; positivity, ?_⟩
  intro n L P hl δ e hp hs he se tile
  obtain ⟨D, ii, nn, mass, bound⟩ := field P hl
  let m := rowMass (windowDensity tile) (1 / e)
  obtain ⟨iw, eq⟩ := window_density_mass P hl
  change (∫ p, windowDensity tile p) = K * P.waste at eq
  obtain ⟨im, cost⟩ := row_mass (w := windowDensity tile)
    (continuous_hole_charge _ 200).measurable iw (one_div_pos.mpr he)
  let f := fun z => 5 * D z + J * m z
  have nm (z) : 0 ≤ m z := integral_nonneg fun _ => ENNReal.toReal_nonneg
  have nf (z) : 0 ≤ f z := add_nonneg (by have := nn z; positivity) (mul_nonneg hj.le (nm z))
  have it : Integrable f := (ii.const_mul 5).add (im.const_mul J)
  let U := {z | e ≤ f z}
  refine ⟨toMeasurable volume U, measurableSet_toMeasurable .., ?_, ?_⟩
  · rw [measure_toMeasurable]
    apply (tail_volume it nf he).trans
    apply ENNReal.ofReal_le_ofReal
    unfold f m
    rw [integral_add (ii.const_mul _) (im.const_mul _), integral_const_mul, integral_const_mul,
      cost, eq]
    have up := (mul_le_of_le_one_right (integral_nonneg nn) se).trans mass
    field_simp
    linarith
  intro p out T band y hy
  have h : 5 * D p + J * m p ≤ e := le_of_not_ge fun h =>
    out (subset_toMeasurable volume U h)
  obtain ⟨a, b⟩ := osc tile (P.pinwheelCompletion_disjoint hl hl) hp hs
    (one_div_pos.mpr he) p y hy
  obtain ⟨c, f'⟩ := bound hp hs p
  constructor
  · linarith only [(norm_sub_norm_le _ _).trans a, h, nn p, band]
  · linarith only [h, f', (abs_le.mp c).1, (abs_sub_abs_le_abs_sub ..).trans b, band]

end SquarePacking.WastedSpace.SharpWaste
