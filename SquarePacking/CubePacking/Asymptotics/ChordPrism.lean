module

public import SquarePacking.HypercubePacking.WallFrame
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp

/-! # Unit-length vertical chords in an oriented cube

A prism cut from the tile has vertical fibers of length exactly one. The volume
omitted is at most five times the transverse width of the chosen intrinsic axis. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.HypercubePacking

/-- Split off the vertical coordinate without changing three-dimensional Lebesgue measure. -/
theorem measurePreserving_verticalCoordinates : MeasurePreserving
    (fun v : ℝ × Point 2 => Fin.cons (α := fun _ : Fin 3 => ℝ) v.1 v.2) := by
  convert (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm _ using 1
  funext v
  exact (Fin.insertNth_zero' v.1 v.2).symm

namespace UnitCube

/-- Signed vertical displacement to the intrinsic midplane perpendicular to axis j. -/
def chordParameter (q : UnitCube 3) (j : Fin 3) (p : Point 3) : ℝ :=
  q.coord p j / q.heightRow 0 j

/-- Points on unit vertical segments centered on the intrinsic midplane of axis j. -/
def chordPrism (q : UnitCube 3) (j : Fin 3) : Set (Point 3) :=
  {p | |chordParameter q j p| < 1 / 2 ∧ ∀ l ≠ j,
    |q.coord p l - chordParameter q j p * q.heightRow 0 l| < (1 - |q.heightRow 0 l|) / 2}

theorem measurableSet_chordPrism (q : UnitCube 3) (j : Fin 3) :
    MeasurableSet (q.chordPrism j) := by
  have hc (l : Fin 3) : Continuous (fun p => q.coord p l) :=
    (continuous_apply l).comp q.continuous_coord
  have ht : Continuous (chordParameter q j) := (hc j).div_const _
  unfold chordPrism
  rw [ofPred_and]
  apply MeasurableSet.inter (isOpen_lt ht.abs continuous_const).measurableSet
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
    (isOpen_lt ((hc l).sub (ht.mul continuous_const)).abs continuous_const).measurableSet

theorem chordPrism_subset_openTile (q : UnitCube 3) {j : Fin 3} (hj : q.heightRow 0 j ≠ 0) :
    q.chordPrism j ⊆ q.openTile := by
  rintro p ⟨ht, h⟩
  apply mem_openTile.mpr
  intro l
  have bound (i : Fin 3) : |chordParameter q j p * q.heightRow 0 i| ≤ |q.heightRow 0 i|/2 := by
    rw [abs_mul]
    linarith only [mul_le_mul_of_nonneg_right ht.le (abs_nonneg (q.heightRow 0 i))]
  by_cases e : l = j
  · subst l
    have he : chordParameter q j p * q.heightRow 0 j = q.coord p j := div_mul_cancel₀ _ hj
    rw [← he, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (q.abs_heightRow_le_one 0 j)).trans_lt ht
  · have htri := abs_sub_le (q.coord p l) (chordParameter q j p * q.heightRow 0 l) 0
    simp only [sub_zero] at htri
    linarith only [h l e, bound l, htri]

theorem coord_vertical (q : UnitCube 3) (w : Point 2) (t : ℝ) (l : Fin 3) :
    q.coord (Fin.cons t w) l = q.coord (Fin.cons 0 w) l + t * q.heightRow 0 l := by
  have hp : Fin.cons (α := fun _ : Fin 3 => ℝ) t w = Fin.cons 0 w + t • Pi.single 0 1 := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [hp, q.coord_add_smul]
  rfl

private theorem mem_unit_interval (s t : ℝ) :
    |s + t| < 1 / 2 ↔ t ∈ Ioo (-s - 1 / 2) (-s + 1 / 2) := by
  rw [abs_lt, mem_Ioo]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]

/-- On any vertical line the selected part of the tile has length zero or one. -/
theorem chordPrism_fiber (q : UnitCube 3) {j : Fin 3} (hj : q.heightRow 0 j ≠ 0) (w : Point 2) :
    volume {t : ℝ | Fin.cons t w ∈ q.chordPrism j} = 0 ∨
      volume {t : ℝ | Fin.cons t w ∈ q.chordPrism j} = 1 := by
  let s := chordParameter q j (Fin.cons 0 w)
  have ht (t : ℝ) : chordParameter q j (Fin.cons t w) = s + t := by
    simp only [s, chordParameter, q.coord_vertical w t, add_div]
    field_simp
  have hrest (t : ℝ) (l : Fin 3) : q.coord (Fin.cons t w) l -
      chordParameter q j (Fin.cons t w) * q.heightRow 0 l =
      q.coord (Fin.cons 0 w) l - s * q.heightRow 0 l := by
    rw [ht, q.coord_vertical w t]; ring
  by_cases h : ∀ l ≠ j, |q.coord (Fin.cons 0 w) l - s * q.heightRow 0 l| <
      (1 - |q.heightRow 0 l|) / 2
  · right
    have hmem (t : ℝ) : Fin.cons t w ∈ q.chordPrism j ↔ |s + t| < 1 / 2 := by
      constructor
      · intro hp
        rw [← ht]
        exact hp.1
      · intro hp
        refine ⟨by rwa [ht], fun l hl => ?_⟩
        rw [hrest]
        exact h l hl
    have he : {t : ℝ | Fin.cons t w ∈ q.chordPrism j} = Ioo (-s - 1 / 2) (-s + 1 / 2) := by
      exact Set.ext fun t => (hmem t).trans (mem_unit_interval s t)
    rw [he, Real.volume_Ioo, show (-s + 1 / 2) - (-s - 1 / 2) = 1 by ring, ENNReal.ofReal_one]
  · left
    have he : {t : ℝ | Fin.cons t w ∈ q.chordPrism j} = ∅ := by
      ext t
      simp only [chordPrism, mem_ofPred_eq, hrest, h, and_false, notMem_empty]
    rw [he, measure_empty]

/-- A central box in intrinsic coordinates gives a lower bound for the prism volume.
This estimate allows any nonhorizontal intrinsic normal. -/
theorem chordPrism_volume_lower (q : UnitCube 3) {j : Fin 3} (hj : q.heightRow 0 j ≠ 0) :
    1 - 5 * q.residualWidth 0 j ≤ volume.real (q.chordPrism j) := by
  let a := |q.heightRow 0 j|
  let b := q.residualWidth 0 j
  have ha : 0 < a := abs_pos.mpr hj
  have ha₁ : a ≤ 1 := q.abs_heightRow_le_one 0 j
  have hb : 0 ≤ b := q.residualWidth_nonneg 0 j
  have hab : 1 ≤ a + b := (q.one_le_sum_abs_heightRow 0).trans_eq (q.sum_abs_eq_width 0 j)
  by_cases hsmall : b < 1 / 2
  · let r (l : Fin 3) := if l = j then a / 2 else 1 / 2 - b
    have hr (l : Fin 3) : 0 ≤ r l := by dsimp [r]; split <;> linarith
    let B := univ.pi fun l => Ioo (-r l) (r l)
    have hB : q.coord ⁻¹' B ⊆ q.chordPrism j := by
      intro p hp
      have h (l : Fin 3) : |q.coord p l| < r l := abs_lt.mpr (mem_univ_pi.mp hp l)
      have hmain : |q.coord p j| < a / 2 := by simpa [r] using h j
      have hp' : |chordParameter q j p| < 1 / 2 := by
        rw [chordParameter, abs_div, lt_div_iff₀ (by norm_num : (0:ℝ)<2)]
        change |q.coord p j| / a * 2 < 1
        field_simp
        linarith
      refine ⟨hp', fun l hl => ?_⟩
      have h₁ : |q.coord p l| < 1 / 2 - b := by simpa [r, hl] using h l
      have h₂ : |q.heightRow 0 l| ≤ b := q.abs_le_residualWidth 0 j l hl
      have h₃ := mul_le_mul_of_nonneg_right hp'.le (abs_nonneg (q.heightRow 0 l))
      have h₄ := abs_sub (q.coord p l) (chordParameter q j p * q.heightRow 0 l)
      rw [abs_mul] at h₄
      linarith
    have hfinite : volume (q.chordPrism j) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume q.openTile ≠ ⊤)
        (measure_mono (q.chordPrism_subset_openTile hj))
    have hvol := measureReal_mono (μ := volume) hB hfinite
    rw [measureReal_def, q.measurePreserving_coord.measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet] at hvol
    have hprod : (volume B).toReal = a * (1 - 2 * b) ^ 2 := by
      dsimp only [B]
      rw [Real.volume_pi_Ioo_toReal (fun l => by linarith only [hr l]),
        Fin.prod_univ_succAbove _ j]
      simp only [r, eq_self, ↓reduceIte, Fin.succAbove_ne, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      ring
    rw [hprod] at hvol
    nlinarith only [hvol, hab, mul_nonneg (sub_nonneg.mpr ha₁) hb,
      mul_nonneg ha.le (sq_nonneg b)]
  · exact (by linarith : 1 - 5 * b ≤ 0).trans measureReal_nonneg

end UnitCube
end SquarePacking.HypercubePacking
