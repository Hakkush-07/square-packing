module

public import SquarePacking.WastedSpace.SharpWaste.Typical.Profiles
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From the smoothed field to actual tile inclinations
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Typical

open Spans Charging Filter

/-- Inclination of the tile containing the point in its interior, or zero. -/
def raw {ι : Type} (tile : ι → UnitSquare) :=
  tileField tile (fun i => (tile i).inclination)

variable {ι : Type} {tile : ι → UnitSquare} {δ x a u η : ℝ}

theorem Separated.raw_bounds (s : Separated tile δ x a u η)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hs : δ ≤ Real.pi / 8) (ph : 0 < η) (z : Point) :
    0 ≤ raw tile z ∧ raw tile z ≤ 1 ∧
    (raw tile z ≤ η / x ^ 12 ∨ (a - u) / x ^ 12 ≤ raw tile z) := by
  unfold raw
  by_cases meet : ∃ i, z ∈ (tile i).openTile
  · obtain ⟨i,hi⟩ := meet
    rw [tileField_of_mem tile hd _ hi]
    exact ⟨(tile i).inclination_nonneg,(s i).1.trans (by linarith [Real.pi_lt_four]),(s i).2⟩
  push Not at meet
  rw [tileField_of_outside _ _ meet]
  exact ⟨le_rfl,zero_le_one,.inl (by positivity)⟩

/-- Below the cutoff the second component vanishes identically. -/
theorem Separated.norm (s : Separated tile δ x a u η) (hs : δ ≤ Real.pi / 8)
    (z : Point) : ‖capField tile δ z‖ = |signedField tile δ z| := by
  have zero : smoothComponent tile (crossCap δ) z = 0 := by
    change (∫ y, tileField tile (crossCap δ ∘ tile) y * angleKernel (z - y)) = 0
    have h : (crossCap δ ∘ tile) = (fun _ => 0) :=
      funext fun i => ite_eq_left ((s i).1.trans hs)
    rw [h]
    simp [tileField]
  rw [capField,zero]
  exact Complex.norm_real _

variable {n : ℕ} {L : ℝ} {P : Packing (Fin n) L L}

theorem raw_completion (P : Packing (Fin n) L L) (hl : 0 ≤ L) :
    raw P.pinwheelCompletion = raw P.tile := by
  funext z
  have hd := P.pinwheelCompletion_disjoint hl hl
  unfold raw
  by_cases hit : ∃ i, z ∈ (P.tile i).openTile
  · obtain ⟨i,hi⟩ := hit
    rw [tileField_of_mem P.tile P.disjoint _ hi,
      tileField_of_mem P.pinwheelCompletion hd _ (i := .inl i) hi]
    rfl
  push Not at hit
  rw [tileField_of_outside _ _ hit]
  by_cases meet : ∃ i, z ∈ (P.pinwheelCompletion i).openTile
  · obtain ⟨i,hi⟩ := meet
    rw [tileField_of_mem _ hd _ hi]
    rcases i with i|i
    · exact (hit i hi).elim
    exact gridSquare_inclination (i.1.gridIndex i.2)
  push Not at meet
  exact tileField_of_outside _ _ meet

/-- The integral error includes holes in the board. The auxiliary
exterior tiling contributes no inclination. -/
theorem raw_total :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {δ x a u η : ℝ}, 0 < δ → δ ≤ Real.pi / 8 →
      Separated P.pinwheelCompletion δ x a u η →
      (∫⁻ z, ENNReal.ofReal |(|signedField P.pinwheelCompletion δ z| - raw P.tile z)|) ≤
        ENNReal.ofReal (C * P.waste) := by
  obtain ⟨C,pc,near⟩ := exists_capField_error
  have area : 0 ≤ (diskArea 200).toReal := ENNReal.toReal_nonneg
  refine ⟨C * (diskArea 200).toReal + 1,by positivity,?_⟩
  intro n L P hl δ x a u η hp hs sep
  let tile := P.pinwheelCompletion
  have hd := P.pinwheelCompletion_disjoint hl hl
  let U := (⋃ i, (tile i).closedTile)ᶜ
  have mu : MeasurableSet U :=
    (MeasurableSet.iUnion fun i => (tile i).isClosed_closedTile.measurableSet).compl
  have m : Measurable (fun z => ENNReal.ofReal (windowDensity tile z)) :=
    (continuous_hole_charge U 200).measurable.ennreal_ofReal
  rw [← raw_completion P hl]
  refine le_trans (b := ∫⁻ z, ENNReal.ofReal C * ENNReal.ofReal (windowDensity tile z) +
    U.indicator (fun _ => (1 : ℝ≥0∞)) z) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [ae_openTile_or_uncovered tile] with z hz
    rcases hz with ⟨i,hi⟩|out
    · have err := (abs_norm_sub_norm_le _ _).trans
        (near tile hd hp hs i z ((tile i).openTile_subset_closedTile hi))
      rw [norm_capVector hp hs,min_eq_left (sep i).1,sep.norm hs] at err
      refine le_add_right (le_trans ?_ ((ENNReal.ofReal_mul pc.le).le))
      unfold raw
      rw [tileField_of_mem tile hd _ hi]
      exact ENNReal.ofReal_le_ofReal (err.trans
        (mul_le_mul_of_nonneg_left (wasteAt_le_windowDensity tile z) pc.le))
    have miss (i) : z ∉ (tile i).openTile := fun hi =>
      out (mem_iUnion.mpr ⟨i,(tile i).openTile_subset_closedTile hi⟩)
    unfold raw
    rw [indicator_of_mem (show z ∈ U from out),tileField_of_outside tile _ miss,sub_zero,abs_abs]
    apply le_add_left
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((signed_bound hd hp z).trans (by linarith [Real.pi_lt_four]))
  obtain ⟨iw,mass⟩ := window_density_mass P hl
  have nw : 0 ≤ P.waste := P.waste_nonneg hl hl
  have mc : Measurable (fun z => ENNReal.ofReal C * ENNReal.ofReal (windowDensity tile z)) :=
    measurable_const.mul m
  rw [lintegral_add_left mc,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_indicator mu,setLIntegral_const,one_mul,
    ← ofReal_integral_eq_lintegral_ofReal iw (ae_of_all _ fun _ => ENNReal.toReal_nonneg),
    mass,show volume U = ENNReal.ofReal P.waste from P.volume_pinwheelCompletion_uncovered hl,
    ← ENNReal.ofReal_mul pc.le,← ENNReal.ofReal_add (by positivity) nw]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end SquarePacking.WastedSpace.SharpWaste.Typical
