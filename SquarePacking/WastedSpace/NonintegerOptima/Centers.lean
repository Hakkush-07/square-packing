module

public import SquarePacking.WastedSpace.TwoOrientationBelow.Separation
public import SquarePacking.Fourier.DetectorConcentration
public import SquarePacking.Transport.RealSectionDefect
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From section errors to a coherent unit-frequency moment -/

@[expose] public section
noncomputable section

open Filter

namespace SquarePacking.WastedSpace.NonintegerOptima

open Chords Fourier TwoOrientationBelow MeasureTheory Set
open scoped ENNReal

variable {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L)

/-- Centres of tiles whose phase is far from 1 in direction d. -/
def bad (d : TransportDirection) (a : ℝ) :=
  Finset.univ.filter fun i => (P.tile i).inclination ≤ a ∧
    1 / 8 ≤ ‖d.component (P.centerPhase (P.tile i).center) - 1‖

theorem bad_count (hl : 0 ≤ L) (d : TransportDirection) {a B : ℝ}
    (sm : a ≤ 1 / 1024) (hb : 0 ≤ B)
    (width : ∀ y : ℝ, 0 ≤ y → volume (Icc 0 L ∩
      d.defectiveSection P.pinwheelCompletion y (1 / 16)) ≤ ENNReal.ofReal B) :
    ((bad P d a).card : ℝ) ≤ L * B := by
  classical
  let s := bad P d a
  let S : Set Point := ⋃ i ∈ s, (P.tile i).openTile
  have ms : MeasurableSet S := (isOpen_biUnion fun i _ => (P.tile i).isOpen_openTile).measurableSet
  have area : volume S = s.card := by
    unfold S
    rw [measure_biUnion_finset (fun i _ j _ ne => P.disjoint ne)
      (fun i _ => (P.tile i).isOpen_openTile.measurableSet)]
    simp
  let G := d.physical ⁻¹' S
  have mg : MeasurableSet G := ms.preimage d.physical.continuous.measurable
  have eq : volume G = volume S := by
    cases d with
    | vertical => rfl
    | horizontal => exact Measure.measurePreserving_swap.measure_preimage ms.nullMeasurableSet
  let Y := (Icc 0 L).indicator (fun _ => ENNReal.ofReal B)
  have bound (y : ℝ) : volume ((fun x => (x, y)) ⁻¹' G) ≤ Y y := by
    have sub (x) (h : (x, y) ∈ G) :
        y ∈ Icc 0 L ∧ x ∈ Icc 0 L ∩ d.defectiveSection P.pinwheelCompletion y (1 / 16) := by
      obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (show d.physical (x, y) ∈ S from h)
      obtain ⟨cap, far⟩ := (Finset.mem_filter.mp hi).2
      have loc := P.openTile_subset i hx
      have box : y ∈ Icc 0 L ∧ x ∈ Icc 0 L := by
        cases d with
        | vertical => exact ⟨Ioo_subset_Icc_self loc.2, Ioo_subset_Icc_self loc.1⟩
        | horizontal => exact ⟨Ioo_subset_Icc_self loc.1, Ioo_subset_Icc_self loc.2⟩
      refine ⟨box.1, box.2, ?_⟩
      have small : (P.tile i).inclination ≤ slopeCutoffAngle := by
        unfold slopeCutoffAngle; linarith [Real.pi_gt_three]
      have z := d.centerPhase_error_of_completion P (P.realCompletion hl hl) hx small
      rw [P.centerPhase_of_mem hx, d.physical.symm_apply_apply] at z
      rw [P.centerPhase_of_mem (P.tile i).center_mem_openTile] at far
      change 1 / 16 ≤ ‖d.phase P.pinwheelCompletion (x, y) - 1‖
      have e : 2 * Real.pi * (P.tile i).inclination ≤ 1 / 16 := by
        linarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (P.tile i).inclination_nonneg]
      exact le_trans (by linarith only [far, e] :
        (1 : ℝ) / 16 ≤ ‖d.component _ - 1‖ - 2 * Real.pi * (P.tile i).inclination)
        (sub_le_iff_le_add'.mpr ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
          (add_le_add z le_rfl)))
    by_cases h : y ∈ Icc 0 L
    · rw [show Y y = _ from indicator_of_mem h _]
      exact (measure_mono fun x hx => (sub x hx).2).trans (width y h.1)
    · have empty : (fun x => (x, y)) ⁻¹' G = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun x hx => h (sub x hx).1
      simp [empty]
  have total : volume G ≤ ENNReal.ofReal (L * B) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm mg]
    apply (lintegral_mono bound).trans
    unfold Y
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_mul hl, mul_comm]
  rw [eq, area, ← ENNReal.ofReal_natCast] at total
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hl hb)).mp total

private theorem good_phase {i : Fin n} {a : ℝ} (lo : (P.tile i).inclination ≤ a)
    (x : i ∉ bad P .horizontal a) (y : i ∉ bad P .vertical a) :
    3 / 4 ≤ (centerMode (P.tile i) 1 1).re := by
  let z := P.centerPhase (P.tile i).center
  have good (d) (h : i ∉ bad P d a) : ‖d.component z - 1‖ < 1 / 8 :=
    lt_of_not_ge fun he => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lo, he⟩)
  have hx : ‖z.1 - 1‖ < 1 / 8 := good .horizontal x
  have hy : ‖z.2 - 1‖ < 1 / 8 := good .vertical y
  have eq : centerMode (P.tile i) 1 1 = z.1 * z.2 := by
    unfold z
    rw [P.centerPhase_of_mem (P.tile i).center_mem_openTile]
    simp [centerMode, planeMode, mode, mul_comm]
  have near : ‖z.1 * z.2 - 1‖ ≤ 1 / 4 := by
    rw [show z.1 * z.2 - 1 = z.1 * (z.2 - 1) + (z.1 - 1) by ring]
    apply (norm_add_le ..).trans
    rw [norm_mul, show ‖z.1‖ = 1 from norm_gridPhase _, one_mul]
    linarith
  rw [eq]
  have val := (abs_le.mp ((Complex.abs_re_le_norm _).trans near)).1
  rw [Complex.sub_re, Complex.one_re] at val
  linarith

/-- A mask at b/2 selects exactly the tiles of inclination a.
Their common Fourier coefficient is independent of the sign. -/
private theorem coherent {a b : ℝ} (hl : 0 ≤ L) (ha : 0 ≤ a) (hb : 0 < b)
    (low : a ≤ b / 2) (pair : ∀ i, (P.tile i).inclination = a ∨ b ≤ (P.tile i).inclination)
    (s : Finset (Fin n)) (many : 3 / 4 * L ^ 2 ≤ s.card)
    (good : ∀ i ∈ s, (P.tile i).inclination = a ∧ i ∉ bad P .horizontal a ∧
      i ∉ bad P .vertical a) :
    a ^ 2 * L ^ 2 / 4 ≤ ‖∑ i, term (P.tile i) b‖ := by
  let f i := -term (P.tile i) b
  have eq (i) (hi : (P.tile i).inclination = a) :
      f i = -(a ^ 2 • centerMode (P.tile i) 1 1) := by
    have w : saturationBump (a / (b/2)) = 1 := by
      apply saturationBump.one_of_mem_closedBall
      change dist _ 0 ≤ 1
      rwa [Real.dist_0_eq_abs, abs_of_nonneg (by positivity), div_le_one (half_pos hb)]
    simp only [f, term, hi, w, mul_one]
  have norm : ‖∑ i, f i‖ = ‖∑ i, term (P.tile i) b‖ := by simp [f]
  rw [← norm]
  apply sum_lower (sq_nonneg _) (by simpa using P.card_le_area hl hl) s many
  · intro i
    rcases pair i with hi | hi
    · rw [eq i hi]
      apply (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans _)
      simp [centerMode]
    · have w : saturationBump ((P.tile i).inclination / (b / 2)) = 0 := by
        apply saturationBump.zero_of_le_dist
        change 2 ≤ dist _ 0
        rw [Real.dist_0_eq_abs, abs_of_nonneg (div_nonneg (P.tile i).inclination_nonneg
          (half_pos hb).le), le_div_iff₀ (half_pos hb)]
        linarith
      simpa [f, term, w] using sq_nonneg a
  · intro i hi
    obtain ⟨he, hx, hy⟩ := good i hi
    rw [eq i he, Complex.neg_re, Complex.real_smul, Complex.re_ofReal_mul]
    linarith only [mul_le_mul_of_nonneg_left (good_phase P he.le hx hy) (sq_nonneg a)]

theorem truncated {a b t : ℝ} (small : t < b)
    (pair : ∀ i, (P.tile i).inclination = a ∨ b ≤ (P.tile i).inclination) (hl : 0 ≤ L) :
    P.smallAngleEnergy t ≤ a ^ 2 * L ^ 2 := by
  apply le_trans (b := ∑ _i : Fin n, a ^ 2)
  · apply Finset.sum_le_sum
    intro i _
    split
    · rename_i hi
      rw [(pair i).resolve_right (by linarith)]
    · positivity
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_comm (a ^ 2), sq L]
  exact mul_le_mul_of_nonneg_right (by simpa using P.card_le_area hl hl) (sq_nonneg a)

/-- If the low energy and the excluded widths are small compared to
the side, the unit-frequency moment sharpens the energy bound to O(E). -/
theorem sharpen :
    ∃ d > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L)
      {a b : ℝ}, 1 ≤ L → 1 ≤ P.waste → 0 ≤ a → 0 < b → a ≤ b / 2 → b ≤ 1 / 2048 →
      (∀ i, (P.tile i).inclination = a ∨ (P.tile i).inclination = b) →
      7 / 8 * L ^ 2 ≤ ((Finset.univ.filter fun i => (P.tile i).inclination = a).card : ℝ) →
      P.waste / b ≤ d * L → a ^ 2 * L ^ 2 ≤ d * L → a ^ 2 * L ^ 2 ≤ C * P.waste := by
  obtain ⟨A, K, δ, hA, hK, hd, width⟩ :=
    exists_section_bound_at (by norm_num : (0 : ℝ) < 1 / 32)
  obtain ⟨J, hJ, upper⟩ := moment_upper
  let t := min δ (1 / (2 * K))
  have tp : 0 < t := by unfold t; positivity
  let d := 1 / (16 * A * (1 / t + 1))
  refine ⟨d, by unfold d; positivity, 8 * J, by positivity, ?_⟩
  intro L n P a b hl he ha hb low tiny pair many gap energy
  have lp := zero_lt_one.trans_le hl
  have sep (i) : (P.tile i).inclination = a ∨ b ≤ (P.tile i).inclination :=
    (pair i).imp_right Eq.ge
  have sm : K * (t * b) < b := by
    have le := (le_div_iff₀ (by positivity : 0 < 2 * K)).mp
      (show t ≤ 1 / (2 * K) from min_le_right ..)
    linarith [mul_le_mul_of_nonneg_right le hb.le]
  have small := (truncated P sm sep lp.le).trans energy
  have cost : A * (P.waste / (t * b) + P.smallAngleEnergy (K * (t * b))) ≤ L / 16 := by
    rw [show P.waste / (t * b) = 1 / t * (P.waste / b) by field_simp]
    apply (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left gap
      (by positivity : 0 ≤ 1 / t)) small) hA.le).trans
    unfold d
    field_simp
    linarith
  have few (dir) : ((bad P dir a).card : ℝ) ≤ L * (L / 16) := by
    apply bad_count P lp.le dir (by linarith) (by positivity)
    intro y hy
    have w := width P lp.le lp.le dir (mul_pos tp hb)
      ((mul_le_of_le_one_right tp.le (by linarith : b ≤ 1)).trans (min_le_left ..)) hy
    rw [show (1 / 32 + 1 / 32 : ℝ) = 1 / 16 by norm_num] at w
    cases dir <;> exact w.trans (ENNReal.ofReal_le_ofReal cost)
  let S := Finset.univ.filter fun i => (P.tile i).inclination = a
  let B := bad P .horizontal a ∪ bad P .vertical a
  have card : 3 / 4 * L ^ 2 ≤ ((S \ B).card : ℝ) := by
    have l : S.card ≤ (S \ B).card + (bad P .horizontal a).card + (bad P .vertical a).card := by
      have c := Finset.card_le_card (show S ⊆ S \ B ∪ B by
        intro i hi
        by_cases h : i ∈ B <;> simp [h, hi])
      have u := Finset.card_union_le (S \ B) B
      have v : B.card ≤ _ := Finset.card_union_le (bad P .horizontal a) (bad P .vertical a)
      omega
    change _ ≤ (S.card : ℝ) at many
    have z := Nat.cast_le (α := ℝ) |>.mpr l
    push_cast at z
    linarith only [z, many, few .horizontal, few .vertical]
  have base := coherent P lp.le ha hb low sep _ card (by
    intro i hi
    simpa [S, B, and_assoc] using hi)
  have top := upper P (θ := a) hl he hb (by linarith) (fun i =>
    (pair i).elim (fun h => by linarith) Eq.le) (fun i =>
    (sep i).imp_left fun h => h.trans_le (le_abs_self _))
  linarith only [base, top, mul_le_mul_of_nonneg_right tiny
    (by positivity : 0 ≤ a ^ 2 * L ^ 2), show 0 ≤ a ^ 2 * L ^ 2 by positivity]

end SquarePacking.WastedSpace.NonintegerOptima
