module

public import SquarePacking.Deficiency.ChordCounting
public import SquarePacking.Geometry.OrientationEnergy
public import SquarePacking.Geometry.RealExteriorGrid
import Mathlib.Tactic.Linarith

/-! # A fixed finite set of orientations forces linear waste

A horizontal line missing the inclined tiles loses at least the fractional
part of the side. The integral of the largest inclination along each line
controls how often the line can meet a tilted tile.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SquarePacking.WastedSpace

private theorem upright_chord (q : UnitSquare) {y : ℝ} (h : q.inclination = 0)
    (hne : (q.chordSection y).Nonempty) : q.chordLength y = 1 := by
  have angle : q.signedAngle = 0 := abs_eq_zero.mp (q.abs_signedAngle.trans h)
  obtain ⟨x,hx⟩ := hne
  have hp : (x,y) ∈ q.canonical.openTile := q.openTile_canonical.symm ▸ hx
  have hy : y - q.center.2 ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
    simpa [UnitSquare.coord, UnitSquare.canonical, angle] using hp.2
  have inside : y ∈ q.chordBand := by
    simp [UnitSquare.chordBand, angle]
    constructor <;> linarith [hy.1,hy.2]
  simp [q.chordLength_on_band inside, angle]

/-- A single row pays either in gaps or in its maximum inclination. -/
private theorem row_cost {k n : ℕ} {L r b : ℝ} (P : Packing (Fin n) L L)
    (eq : L = k + r) (hr : 0 ≤ r) (hr' : r < 1) (hb : 0 < b)
    (gap : ∀ i, (P.tile i).inclination = 0 ∨ b ≤ (P.tile i).inclination) (y : ℝ) :
    r * b ≤ b * (L - ∑ i, (P.tile i).chordLength y) +
      r * lineInclination P.pinwheelCompletion Prod.snd y := by
  classical
  let Y := lineInclination P.pinwheelCompletion Prod.snd
  have hL : 0 ≤ L := eq.symm ▸ add_nonneg (Nat.cast_nonneg k) hr
  have width := P.sum_chordLength_le_width hL y
  by_cases h : b ≤ Y y
  · exact le_add_of_nonneg_of_le (mul_nonneg hb.le (sub_nonneg.mpr width))
      (mul_le_mul_of_nonneg_left h hr)
  let s := Finset.univ.filter fun i => ((P.tile i).chordSection y).Nonempty
  have count : ∑ i, (P.tile i).chordLength y = (s.card : ℝ) := by
    rw [← Finset.sum_subset (Finset.subset_univ s) ?_]
    · have one : ∀ i ∈ s, (P.tile i).chordLength y = 1 := by
        intro i hi
        have hit := (Finset.mem_filter.mp hi).2
        apply upright_chord _ _ hit
        refine (gap i).resolve_right (fun big => h (big.trans ?_))
        obtain ⟨x,hx⟩ := hit
        exact inclination_le_lineInclination P.pinwheelCompletion Prod.snd
          (i := Sum.inl i) (p := (x,y)) ((P.tile i).openTile_subset_closedTile hx)
      rw [Finset.sum_congr rfl one]
      simp
    · intro i _ hi
      have empty : (P.tile i).chordSection y = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp fun hh => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hh⟩)
      simp [UnitSquare.chordLength,empty]
  have lt : (s.card : ℝ) < k + 1 := by linarith
  have le : s.card ≤ k := Nat.le_of_lt_succ (by exact_mod_cast lt)
  have le' : (s.card : ℝ) ≤ k := by exact_mod_cast le
  rw [count,mul_comm r b]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (by linarith) hb.le)
    (mul_nonneg hr (lineInclination_nonneg _ _ _))

/-- Quantitative obstruction when every nonzero inclination is at least b.
In particular the coefficient of L is positive for every 0 < r < 1. -/
theorem waste_of_inclination_gap :
    ∃ C > (0 : ℝ), ∀ {k n : ℕ} {r b : ℝ}, 0 ≤ r → r < 1 → 0 < b →
      ∀ P : Packing (Fin n) (k + r) (k + r),
        (∀ i, (P.tile i).inclination = 0 ∨ b ≤ (P.tile i).inclination) →
        r * b * (k + r) / (b + C * r) ≤ P.waste := by
  obtain ⟨C,hC,budget⟩ := exists_lineInclination_budget.{0}
  refine ⟨C,hC,?_⟩
  intro k n r b hr hr' hb P gap
  let L := (k : ℝ) + r
  have hL : 0 ≤ L := by unfold L; positivity
  let Y := lineInclination P.pinwheelCompletion Prod.snd
  let gapAt (y : ℝ) := L - ∑ i, (P.tile i).chordLength y
  let J := Icc 0 L
  have hj : volume J ≠ ⊤ := measure_Icc_lt_top.ne
  have hw := P.volume_pinwheelCompletion_uncovered hL
  obtain ⟨_,hiY,cost⟩ := budget _ P.pinwheelCompletion (P.pinwheelCompletion_disjoint hL hL)
    (rect L L) (isCompact_Icc.prod isCompact_Icc) P.pinwheelCompletion_tilted
    (hw.trans_ne ENNReal.ofReal_ne_top)
  rw [hw, ENNReal.toReal_ofReal (P.waste_nonneg hL hL)] at cost
  have bound : (∫ y in J, Y y) ≤ C * P.waste :=
    (setIntegral_le_integral hiY (ae_of_all _ (lineInclination_nonneg _ _))).trans
      ((le_add_of_nonneg_left (integral_nonneg (lineInclination_nonneg _ _))).trans cost)
  have hi := integrable_finsetSum Finset.univ (fun i _ => (P.tile i).integrable_chordLength)
  have hig : IntegrableOn gapAt J := (integrableOn_const hj).sub hi.integrableOn
  have loss : (∫ y in J, gapAt y) = P.waste := by
    unfold gapAt
    rw [integral_sub (integrableOn_const hj) hi.integrableOn, integral_finsetSum _
      (fun i _ => (P.tile i).integrable_chordLength.integrableOn), setIntegral_const]
    simp [J,L,P.integral_chordLength_height,measureReal_def,Real.volume_Icc,
      Packing.waste,ENNReal.toReal_ofReal (show 0 ≤ (k : ℝ) + r from hL)]
  have row := setIntegral_mono_on (s := J) (f := fun _ => r * b)
    (g := fun y => b * gapAt y + r * Y y) (integrableOn_const hj)
    ((hig.const_mul b).add (hiY.integrableOn.const_mul r)) measurableSet_Icc
    (fun y _ => row_cost P (k := k) rfl hr hr' hb gap y)
  rw [setIntegral_const, smul_eq_mul, integral_add (hig.const_mul b) (hiY.integrableOn.const_mul r),
    integral_const_mul, integral_const_mul, loss] at row
  have len : volume.real J = L := by
    rw [measureReal_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hL]
  rw [len] at row
  apply (div_le_iff₀ (by positivity : 0 < b + C * r)).mpr
  unfold L at row
  linarith only [row, mul_le_mul_of_nonneg_left bound hr]

/-- In a fixed finite list, the nonupright inclinations stay away from zero. -/
theorem finite_orientation_gap (S : Finset Real.Angle) :
    ∃ b > (0 : ℝ), ∀ q : UnitSquare, orientation q.angle ∈ S →
      q.inclination = 0 ∨ b ≤ q.inclination := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_pos,fun q h => by simp at h⟩
  | @insert a S _ ih =>
    obtain ⟨b,hb,gap⟩ := ih
    let d := dist a (orientation 0) / 4
    let t := if d = 0 then b else d
    have ht : 0 < t := by
      unfold t
      split
      · exact hb
      · exact lt_of_le_of_ne (by unfold d; positivity) (Ne.symm (by assumption))
    refine ⟨min b t,lt_min hb ht,?_⟩
    intro q h
    rcases Finset.mem_insert.mp h with ha|hs
    · have eq : q.inclination = d := by
        rw [q.inclination_eq_orientationDist,orientationDist,ha]
      rw [eq]
      by_cases hd : d = 0
      · exact Or.inl hd
      · exact Or.inr ((min_le_right _ t).trans_eq (ite_eq_right hd))
    · exact (gap q hs).imp_right ((min_le_left b t).trans ·)

/-- With a fixed finite set of signed orientations and fixed fractional part,
the constant is uniform in the integer part, tile count and positions. -/
theorem fixed_orientations_linear (S : Finset Real.Angle) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ c > (0 : ℝ), ∀ {k n : ℕ} (P : Packing (Fin n) (k + r) (k + r)),
      (∀ i, orientation (P.tile i).angle ∈ S) → c * (k + r) ≤ P.waste := by
  obtain ⟨b,hb,gap⟩ := finite_orientation_gap S
  obtain ⟨C,hC,applyGap⟩ := waste_of_inclination_gap
  refine ⟨r * b / (b + C * r),by positivity,?_⟩
  intro k n P h
  rw [div_mul_eq_mul_div]
  exact applyGap hr.le hr' hb P (fun i => gap _ (h i))

end SquarePacking.WastedSpace
