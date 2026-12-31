module

public import SquarePacking.SquareCovering.Sharp.AffineModel
public import SquarePacking.SquareCovering.Sharp.Variation
import Mathlib.Tactic.Linarith

/-! # Passing from the sum on trajectories to the unit comparison phase -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste Rigidity.Current

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s r H R S B : ℝ}
  {d : TransportDirection} {v : Point → ℝ} {F : TransverseFlow v s} {D : ℝ → ℝ}

/-- The physical unit character used in the profile estimates. -/
def character (t : Fin n → UnitSquare) (L : ℝ) (d : TransportDirection) (p : Point) :=
  axialPhase (d.sectionTile ∘ complete t L) (d.physical.symm p)

theorem measurable_character (t : Fin n → UnitSquare) (L : ℝ) (d : TransportDirection) :
    Measurable (character t L d) :=
  (unit_measurable _).comp d.physical.symm.continuous.measurable

def clipped (t : Fin n → UnitSquare) (L : ℝ) (d : TransportDirection) (b : ℂ) (p : Point) :=
  min 2 ‖fullPhase d (complete t L) p - b‖

theorem measurable_clipped (t : Fin n → UnitSquare) (L : ℝ) (d : TransportDirection) (b : ℂ) :
    Measurable (clipped t L d b) :=
  measurable_const.min ((measurable_fullPhase ..).sub measurable_const).norm

theorem clipped_bound (t : Fin n → UnitSquare) (L : ℝ) (d : TransportDirection)
    (b : ℂ) (p : Point) : clipped t L d b p ∈ Icc 0 2 :=
  ⟨le_min (by norm_num) (norm_nonneg _), min_le_left ..⟩

theorem unit_or_multiple (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (d : TransportDirection) :
    ∀ᵐ p ∂volume, 1 ≤ excessDensity t L p ∨
      fullPhase d (complete t L) (d.physical.symm p) = character t L d p := by
  have edge : ∀ᵐ p ∂volume,
      ∀ j, p ∈ (complete t L j).closedTile → p ∈ (complete t L j).openTile := by
    refine ae_all_iff.mpr fun j => ?_
    filter_upwards [(complete t L j).closedTile_ae_eq_openTile] with p hp
    exact hp.mp
  filter_upwards [edge, completed_density t hl] with p interior eq
  obtain ⟨a, _, mem⟩ := incident c hl opt p
  rw [tsum_eq_sum (s := a) (fun i hi => indicator_of_notMem (mt (mem i).mpr hi) _),
    Finset.sum_congr rfl (fun i hi => indicator_of_mem ((mem i).mp hi) (1 : Point → ℝ))] at eq
  simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one] at eq
  by_cases big : 2 ≤ a.card
  · have two : (2 : ℝ) ≤ a.card := by exact_mod_cast big
    exact Or.inl (by linarith only [eq, two])
  obtain ⟨i, hi, _⟩ := c.label hl p
  have only (j) (hj : p ∈ (complete t L j).closedTile) : j = i :=
    Finset.card_le_one.mp (by omega : a.card ≤ 1) j ((mem j).mpr hj) i ((mem i).mpr hi)
  have unit : character t L d p =
      (d.sectionTile (complete t L i)).verticalPhase (d.physical.symm p) := by
    apply single_factor (d.sectionTile ∘ complete t L)
    · simpa [TransportDirection.openTile_sectionTile] using interior i hi
    · intro j hj
      apply only j
      exact (complete t L j).openTile_subset_closedTile (by
        simpa [TransportDirection.openTile_sectionTile] using hj)
  have full : fullPhase d (complete t L) (d.physical.symm p) = character t L d p := by
    rw [unit, fullPhase, tsum_eq_single i]
    · rw [indicator_of_mem (by simpa [TransportDirection.closedTile_sectionTile] using hi)]
      simp [Rigidity.Current.jump]
    · exact fun j hj => indicator_of_notMem (fun hit =>
        hj (only j (by simpa [TransportDirection.closedTile_sectionTile] using hit))) _
  exact Or.inr full

theorem compare_phases (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (d : TransportDirection) {b : ℂ} (hb : ‖b‖ = 1) :
    ∀ᵐ p ∂volume, ‖character t L d p - b‖ ≤
      clipped t L d b (d.physical.symm p) + 2 * excessDensity t L p := by
  filter_upwards [unit_or_multiple c hl opt d] with p hp
  have bd : ‖character t L d p - b‖ ≤ 2 :=
    (norm_sub_le ..).trans_eq (by norm_num [character, hb])
  rcases hp with big | full
  · linarith only [bd, big, (clipped_bound t L d b (d.physical.symm p)).1]
  rw [clipped, full, min_eq_right bd]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (c.density_nonneg _))

theorem physical_box (d : TransportDirection) (z : Point) (R : ℝ) :
    d.physical ⁻¹' box (d.physical z) R = box z R := by
  ext p
  cases d <;> simp [mem_box_iff, TransportDirection.physical, and_comm]

theorem compare_box (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (d : TransportDirection) {b : ℂ} (hb : ‖b‖ = 1) (z : Point) (R : ℝ) :
    (∫ p in box (d.physical z) R, ‖character t L d p - b‖) ≤
      (∫ p in box z R, clipped t L d b p) +
        2 * ∫ p in box (d.physical z) (R + 1), density t L 12 p := by
  let f (p) := clipped t L d b (d.physical.symm p)
  have ii : IntegrableOn f (box (d.physical z) R) := by
    apply (integrableOn_const (C := (2 : ℝ)) (compact_box _ _).measure_ne_top).mono'
      ((measurable_clipped ..).comp d.physical.symm.continuous.measurable).aestronglyMeasurable
    exact ae_of_all _ fun p => by
      have a := clipped_bound t L d b (d.physical.symm p)
      rw [Real.norm_eq_abs, Function.comp_apply, abs_of_nonneg a.1]; exact a.2
  have eq := (physical_preserves d).setIntegral_preimage_emb (physical_emb d) f
    (box (d.physical z) R)
  simp only [physical_box, f, LinearIsometryEquiv.symm_apply_apply] at eq
  have idn := (c.integral_density hl).1.integrableOn (s := box (d.physical z) R)
  apply (integral_mono_ae (character_distance (measurable_character t L d)
    (fun _ => norm_axialPhase ..) b _ _) (ii.add (idn.const_mul 2))
    (ae_restrict_of_ae (compare_phases c hl opt d hb))).trans
  rw [integral_add' ii (idn.const_mul _), integral_const_mul]
  exact add_le_add eq.ge (mul_le_mul_of_nonneg_left (mass_box c hl _ _) (by norm_num))

end SquarePacking.SquareCovering.Sharp
