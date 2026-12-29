module

public import SquarePacking.WastedSpace.SharpWaste.FieldBounds
import SquarePacking.WastedSpace.SharpWaste.Spans.LineCuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One exceptional set for all strips and all column tests

Charge a unit for missing points and the radius-ten error on covered
points. Selecting rows globally avoids any dependence on column choices.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripCover

open WastedSpace.SharpWaste

private theorem row_cut {D : Point → ℝ} (md : Measurable D) (nd : ∀ z, 0 ≤ D z)
    (id : Integrable D) {A η : ℝ} (pos : 0 < η) (mass : (∫ z, D z) ≤ A) :
    ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (A / η) ∧
      ∀ y ∉ U, Integrable (fun x => D (x, y)) ∧ (∫ x, D (x, y)) ≤ η := by
  let F := fun z => ENNReal.ofReal (D z)
  have mf : Measurable F := md.ennreal_ofReal
  have b : (∫⁻ y, ∫⁻ x, F (x, y)) ≤ ENNReal.ofReal (A / η * η) := by
    rw [← lintegral_prod_symm F mf.aemeasurable, ← Measure.volume_eq_prod,
      div_mul_cancel₀ _ pos.ne']
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal id (ae_of_all _ nd)]
    exact ENNReal.ofReal_le_ofReal mass
  obtain ⟨U, mu, size, ok⟩ := Spans.width_markov mf.lintegral_prod_left' pos b
  refine ⟨U, mu, size, ?_⟩
  intro y hy
  have it : Integrable (fun x => D (x, y)) := by
    refine ⟨(md.comp (measurable_id'.prodMk measurable_const)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (nd _)]
    exact (ok y hy).trans_lt ENNReal.ofReal_lt_top
  refine ⟨it, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff pos.le,
    ofReal_integral_eq_lintegral_ofReal it (ae_of_all _ fun x => nd (x, y))]
  exact ok y hy

/-- The same density controls all smoothing cutoffs. Its row integral
is at most η off a set of heights of width O(waste / η). -/
theorem row_errors :
    ∃ C > (0 : ℝ), ∀ {n k : ℕ} (P : Packing (Fin n) k k) {η : ℝ}, 0 < η →
      ∃ (U : Set ℝ) (D : Point → ℝ), MeasurableSet U ∧
        volume U ≤ ENNReal.ofReal (C * P.waste / η) ∧ (∀ z, 0 ≤ D z) ∧
        (∀ y ∉ U, Integrable (fun x => D (x, y)) ∧ (∫ x, D (x, y)) ≤ η) ∧
        (∀ z ∈ rect k k, (∀ i, z ∉ (P.tile i).openTile) → 1 ≤ D z) ∧
        ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → ∀ i z, z ∈ (P.tile i).openTile →
          min (P.tile i).inclination δ ≤ ‖capField P.pinwheelCompletion δ z‖ + D z := by
  obtain ⟨A, ha, est⟩ := exists_capField_error
  refine ⟨A * (diskArea 10).toReal + 1, by positivity, ?_⟩
  intro n k P η pos
  let tile := P.pinwheelCompletion
  let G := gaps tile
  let D := fun z => A * wasteAt tile z + G.indicator (fun _ => 1) z
  have hl := Nat.cast_nonneg (α := ℝ) k
  have hd := P.pinwheelCompletion_disjoint hl hl
  have nw := P.waste_nonneg hl hl
  have hv := P.volume_pinwheelCompletion_uncovered hl
  have hg := volume_pinwheel_gaps P hl
  obtain ⟨iw, mass⟩ := integral_wasteAt tile (hv.trans_ne ENNReal.ofReal_ne_top)
  have ic : IntegrableOn (fun _ => (1 : ℝ)) G :=
    integrableOn_const (hg.trans_ne ENNReal.ofReal_ne_top)
  have ii := ic.integrable_indicator (measurable_gaps tile)
  have md : Measurable D := (measurable_const.mul (measurable_wasteAt tile)).add
    (measurable_const.indicator (measurable_gaps tile))
  have nn (z) : 0 ≤ D z := add_nonneg (mul_nonneg ha.le (wasteAt_nonneg ..))
    (indicator_nonneg (fun _ _ => zero_le_one) _)
  have cost : (∫ z, D z) ≤ (A * (diskArea 10).toReal + 1) * P.waste := by
    unfold D
    rw [integral_add (iw.const_mul A) ii, integral_const_mul, mass, hv, ENNReal.toReal_ofReal nw,
      integral_indicator (measurable_gaps tile), setIntegral_const, smul_eq_mul,
      measureReal_def, hg, ENNReal.toReal_ofReal nw]
    exact le_of_eq (by ring)
  obtain ⟨U, mu, size, good⟩ := row_cut md nn ((iw.const_mul _).add ii) pos cost
  refine ⟨U, D, mu, size, nn, good, ?_, ?_⟩
  · intro z hz miss
    have gap : z ∈ G := by
      rintro h
      obtain ⟨i | j, hi⟩ := mem_iUnion.mp h
      · exact miss i hi
      exact disjoint_left.mp (j.1.openTile_disjoint_rect k k j.2) hi hz
    unfold D
    rw [indicator_of_mem gap]
    exact le_add_of_nonneg_left (mul_nonneg ha.le (wasteAt_nonneg ..))
  intro δ pd sd i z hz
  have err := (abs_norm_sub_norm_le _ _).trans (est tile hd pd sd (.inl i) z
    ((P.tile i).openTile_subset_closedTile hz))
  rw [norm_capVector pd sd] at err
  apply le_trans _ (add_le_add le_rfl (le_add_of_nonneg_right
    (indicator_nonneg (s := G) (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) z)))
  change min (tile (.inl i)).inclination δ ≤ ‖capField tile δ z‖ + A * wasteAt tile z
  linarith only [(abs_le.mp err).1]

end SquarePacking.Deficiency.StripCover
