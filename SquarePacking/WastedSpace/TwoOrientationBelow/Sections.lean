module

public import SquarePacking.WastedSpace.BelowInteger
public import SquarePacking.WastedSpace.Chords.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The middle-height test with a selected family of tiles

A short chord on a test row forces the entire tile to be in the defective
part of each section. On selected tiles the envelope for the inclination
is just their common upper bound. The other tiles are paid for by projection.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.TwoOrientationBelow

open Chords

variable {L : ℝ} {n k : ℕ} (P : Packing (Fin n) L L)

private theorem weight_bound {m : ℕ} (hl : 0 ≤ L) (s : Finset (Fin n)) {a D : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ D) (cap : ∀ i ∈ s, (P.tile i).inclination ≤ a)
    (width : ∀ y : ℝ, 0 ≤ y →
      volume (Icc 0 L ∩ TransportDirection.vertical.defectiveSection P.pinwheelCompletion y
        (1 / 2)) ≤ ENNReal.ofReal D) :
    (∑ i ∈ s, (P.tile i).chordWeight m) ≤ a * L * D := by
  let Z (y : ℝ) := if 0 ≤ y then
    Icc 0 L ∩ TransportDirection.vertical.defectiveSection P.pinwheelCompletion y (1 / 2) else ∅
  have hz (y) : volume (Z y) ≤ ENNReal.ofReal D := by
    by_cases hy : 0 ≤ y
    · simpa only [Z,ite_eq_left hy] using width y hy
    · simp [Z,hy]
  have sub (i : Fin n) (h : (P.tile i).chordWeight m ≠ 0) {p : Point}
      (hp : p ∈ (P.tile i).openTile) : p.1 ∈ Z p.2 := by
    have box := P.openTile_subset i hp
    simp only [Z,ite_eq_left box.2.1.le]
    exact ⟨Ioo_subset_Icc_self box.1,chordWeight_defect_of_mem P.pinwheelCompletion
      (P.pinwheelCompletion_disjoint hl hl) (Sum.inl i) h hp⟩
  let β := (Icc 0 L).indicator (fun _ => a)
  have int : Integrable β := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const measure_Icc_lt_top.ne)
  have pos (y) : 0 ≤ β y := indicator_nonneg (fun _ _ => ha) y
  have row (i) (hi : i ∈ s) (y) (hit : ((P.tile i).chordSection y).Nonempty) :
      (P.tile i).inclination ≤ β y := by
    obtain ⟨x,hx⟩ := hit
    change (x,y) ∈ (P.tile i).openTile at hx
    have hy : y ∈ Icc 0 L := Ioo_subset_Icc_self (P.openTile_subset i hx).2
    simpa only [β,indicator_of_mem hy] using cap i hi
  have h := P.sum_selected_chordWeight s Z hd hz sub int pos row
  have eq : (∫ y, β y) = a * L := by
    rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul]
    simp [measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal hl,mul_comm]
  rwa [eq] at h

/-- R covers rows meeting the omitted family. Its integral is charged once,
independently of the number of tiles on each such row. -/
theorem selected_height :
    ∃ A K δ : ℝ, 0 < A ∧ 0 < K ∧ 0 < δ ∧
      ∀ {L : ℝ} {k n : ℕ} (P : Packing (Fin n) L L),
      1 ≤ L → (k : ℝ) - 1 / 2 ≤ L → L < k → 1 ≤ P.waste →
      ∀ {t a : ℝ}, 0 < t → t ≤ δ → 0 ≤ a → ∀ s : Finset (Fin n),
      (∀ i ∈ s, (P.tile i).inclination ≤ a) →
      ∀ R : ℝ → ℝ, Integrable R → (∀ y, 0 ≤ R y) →
      (∀ i y, ((P.tile i).chordSection y).Nonempty → i ∈ s ∨ 1 ≤ R y) →
      L ≤ A * (P.waste ^ 2 + a * L * (P.waste / t + P.smallAngleEnergy (K * t))) +
        8 * ∫ y, R y := by
  obtain ⟨D,K,δ,hD,hK,hd,width⟩ := exists_real_phaseDefect_section_bound
  obtain ⟨M,hM,coarse⟩ := exists_realPacking_angularEnergy_bound.{0}
  refine ⟨8 * (1 + 257*M + 2*D),K,δ,by positivity,hK,hd,?_⟩
  intro L k n P hl half lt big t a ht td ha s cap R hi hn paid
  have lp := zero_lt_one.trans_le hl
  have he := zero_lt_one.trans_le big
  have hk : 1 < k := by exact_mod_cast (hl.trans_lt lt)
  let m := k - 1
  have hm : (m : ℝ) = (k : ℝ) - 1 := by unfold m; rw [Nat.cast_sub hk.le,Nat.cast_one]
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have raw := P.height_le_chordWeight_of_selection lp.le (show (m : ℝ) ≤ L by linarith)
    (fun y => (P.sum_chordLength_le_width lp.le y).trans_lt lt) s hi hn paid
  have es := P.smallAngleEnergy_nonneg (K*t)
  have hw := weight_bound P (m := m) lp.le s ha
    (show 0 ≤ D * (P.waste/t + P.smallAngleEnergy (K*t)) by positivity)
    cap (fun y hy => width P lp.le lp.le .vertical ht td hy)
  have hL : L/8 ≤ (m/2 : ℝ) * (L - (k - 1 : ℝ)) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sub_nonneg.mpr half)]
  let T := a * L * (P.waste / t + P.smallAngleEnergy (K*t))
  have nn : 0 ≤ T := by dsimp [T]; positivity
  have e : P.waste ≤ P.waste ^ 2 := by nlinarith
  have bound : L ≤ 8 * (P.waste ^ 2 + 257*M*P.waste ^ 2 + 2*D*T) + 8 * ∫ y, R y := by
    dsimp [T]
    linarith only [hL.trans raw,hw,e,coarse (Fin n) P lp.le lp.le]
  apply bound.trans
  change _ ≤ 8 * (1 + 257*M + 2*D) * (P.waste ^ 2 + T) + _
  linarith only [nn,mul_nonneg hD.le (sq_nonneg P.waste),mul_nonneg hM.le nn]


/-- If the steep family has short projections, discarding all the rows it
meets costs at most half the lower bound. -/
theorem height_bound :
    ∃ A K δ d : ℝ, 0 < A ∧ 0 < K ∧ 0 < δ ∧ 0 < d ∧
      ∀ {L : ℝ} {k n : ℕ} (P : Packing (Fin n) L L),
      1 ≤ L → (k : ℝ) - 1 / 2 ≤ L → L < k → 1 ≤ P.waste →
      ∀ {a b : ℝ}, 0 ≤ a → 0 < b → P.waste ≤ d * b * L →
      (∀ i, (P.tile i).inclination ≤ a ∨ b ≤ (P.tile i).inclination) →
      ∀ {t : ℝ}, 0 < t → t ≤ δ →
      L ≤ A * (P.waste ^ 2 + a * L * (P.waste / t + P.smallAngleEnergy (K * t))) := by
  obtain ⟨A,K,δ,hA,hK,hd,main⟩ := selected_height
  obtain ⟨C,hC,projection⟩ := exists_projection
  refine ⟨2*A,K,δ,1/(16*C),by positivity,hK,hd,by positivity,?_⟩
  intro L k n P hl half lt big a b ha hb small sep t ht td
  obtain ⟨H,_,iH,pos,dom,total⟩ := projection P (zero_le_one.trans hl) 0 (by norm_num)
  let s := Finset.univ.filter (fun i => (P.tile i).inclination ≤ a)
  have paid (i) (y) (h : ((P.tile i).chordSection y).Nonempty) : i ∈ s ∨ 1 ≤ H y / b := by
    rcases sep i with ihi|ihi
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ihi⟩)
    right
    apply (one_le_div hb).mpr
    apply ihi.trans (dom i y ?_)
    obtain ⟨x,hx⟩ := h
    exact ⟨x,by simpa [cut,shear,UnitSquare.chordSection] using hx⟩
  have z := main P hl half lt big ht td ha s (fun _ h => (Finset.mem_filter.mp h).2)
    (fun y => H y / b) (iH.div_const b) (fun y => div_nonneg (pos y) hb.le) paid
  rw [integral_div] at z
  have bd : (∫ y, H y) / b ≤ L/16 := by
    rw [div_le_iff₀ hb]
    apply total.trans
    apply (mul_le_mul_of_nonneg_left small hC.le).trans_eq
    field_simp
  linarith only [z,bd]

end SquarePacking.WastedSpace.TwoOrientationBelow
