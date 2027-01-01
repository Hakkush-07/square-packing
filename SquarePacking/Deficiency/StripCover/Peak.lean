module

public import SquarePacking.Deficiency.CompressionNecessity
import SquarePacking.Fourier.IntegerRigidity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Strict compression on a selection of rows

The tested rows may be any measurable part of the middle halves. A second set of rows contains
the selected tiles. Only the latter set enters the phase width estimate.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripCover

private theorem defect_width :
    ∃ C > (0 : ℝ), ∀ {k n : ℕ} (P : Packing (Fin n) k k), 1 ≤ P.waste → ∀ y,
      volume (TransportDirection.vertical.defectiveSection P.gridCompletion y (1 / 2)) ≤
        ENNReal.ofReal (C * P.waste ^ (5 / 3 : ℝ)) := by
  obtain ⟨D, K, δ, hd, hk, hδ, width⟩ := exists_phaseDefect_section_bound.{0}
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨A, ha, energy⟩ := exists_smallAngleRigidity
  let c := min δ (1 / K)
  have hc : 0 < c := lt_min hδ (by positivity)
  refine ⟨D * (1 / c + A), by positivity, ?_⟩
  intro k n P he y
  obtain ⟨ht, htδ, low⟩ := energy_cutoff_admissible he (zero_lt_one.trans_le hk) hδ
  apply (width _ P .vertical ht htδ y).trans
  apply ENNReal.ofReal_le_ofReal
  have small := (P.monotone_smallAngleEnergy low).trans (energy P he)
  rw [div_energy_cutoff (zero_lt_one.trans_le he), mul_assoc D, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl small) hd.le

variable {k n : ℕ} {P : Packing (Fin n) k k}

/-- Count only tiles that could contribute at an end on a middle height. -/
private theorem charged_count {S : Finset (Fin n)} {A : Set ℝ} {B : ℝ}
    (ha : MeasurableSet A) (fa : volume A ≠ ⊤)
    (cover : ∀ i ∈ S, ∀ y, 0 < (P.tile i).chordLength y → y ∈ A)
    (hb : 0 ≤ B)
    (width : ∀ y, volume (TransportDirection.vertical.defectiveSection P.gridCompletion y
      (1 / 2)) ≤ ENNReal.ofReal B) :
    ((S.filter (fun i => (P.tile i).chordWeight k ≠ 0)).card : ℝ) ≤ volume.real A * B := by
  classical
  let s := S.filter fun i => (P.tile i).chordWeight k ≠ 0
  have pt (y : ℝ) (_ : y ∈ A) : ∑ i ∈ s, (P.tile i).chordLength y ≤ B := by
    have h := P.sum_chordLength_le_measure s y ((width y).trans_lt ENNReal.ofReal_lt_top).ne
      (fun i hi x hx => chordWeight_defect_of_mem P.gridCompletion P.gridCompletion_disjoint
        (Sum.inl i) (Finset.mem_filter.mp hi).2 (p := (x, y)) hx)
    exact h.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (width y)).trans_eq
      (ENNReal.toReal_ofReal hb))
  have hi (i : Fin n) (_ : i ∈ s) := (P.tile i).integrable_chordLength.integrableOn (s := A)
  have one (i : Fin n) (h : i ∈ s) : ∫ y in A, (P.tile i).chordLength y = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, UnitSquare.integral_chordLength]
    intro y hy
    exact le_antisymm (le_of_not_gt fun hp =>
      hy (cover i (Finset.mem_filter.mp h).1 y hp)) ((P.tile i).chordLength_nonneg y)
  have area := setIntegral_mono_on (integrable_finsetSum s hi) (integrableOn_const fa) ha pt
  rw [integral_finsetSum _ hi, setIntegral_const, smul_eq_mul, Finset.sum_congr rfl one] at area
  simpa [s] using area

private def central (q : UnitSquare) := q.chordBand.indicator fun _ => (1 : ℝ)

private theorem central_integrable (q : UnitSquare) {T : Set ℝ} (ft : volume T ≠ ⊤) :
    IntegrableOn (central q) T :=
  (integrableOn_const ft).indicator q.measurableSet_chordBand

/-- Only the tiles meeting the tested rows have to fit in the shorter width. -/
def ShortOn (P : Packing (Fin n) k k) (S : Finset (Fin n)) : Prop :=
  1 ≤ P.waste ∧ ∃ x : ℝ, 0 < x ∧ x < k ∧ ∀ i ∈ S, (P.tile i).closedTile ⊆ rect x k

theorem short_on (hk : 0 < k) (hc : P.StrictlyCompressed) (S : Finset (Fin n)) :
    ShortOn P S := by
  refine ⟨P.one_le_waste_of_strictlyCompressed hk hc, ?_⟩
  obtain ⟨x, px, lt, sub⟩ := hc
  exact ⟨x, px, lt, fun i _ => sub i⟩

private theorem counted (S : Finset (Fin n)) (hc : ShortOn P S) (y : ℝ) :
    ∑ i ∈ S, central (P.tile i) y ≤ (k : ℝ) - 1 := by
  classical
  obtain ⟨x, hx, hxk, sub⟩ := hc.2
  let s := S.filter fun i => y ∈ (P.tile i).chordBand
  have lt : (s.card : ℝ) < k := calc
    _ = ∑ _ ∈ s, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ s, (P.tile i).chordLength y := Finset.sum_le_sum fun i h =>
      (P.tile i).one_le_chordLength_on_band (Finset.mem_filter.mp h).2
    _ ≤ volume.real (Icc 0 x) := P.sum_chordLength_le_measure s y measure_Icc_lt_top.ne
      (fun i hi _ hz => (sub i (Finset.mem_filter.mp hi).1
        ((P.tile i).openTile_subset_closedTile (a := (_, y)) hz)).1)
    _ < _ := by simpa [Real.volume_real_Icc, max_eq_left hx.le] using hxk
  have card : (s.card : ℝ) + 1 ≤ k := by
    exact_mod_cast Nat.succ_le_of_lt (show s.card < k by exact_mod_cast lt)
  simp only [central, Set.indicator, Finset.sum_boole]
  exact le_sub_iff_add_le.mpr card

private theorem tile_bound {T : Set ℝ} (ht : MeasurableSet T) (ft : volume T ≠ ⊤)
    (mt : T ⊆ middleHeights k) (q : UnitSquare) (small : q.inclination ≤ 1 / 16) :
    (∫ y in T, q.chordLength y) ≤ (∫ y in T, central q y) +
      q.inclination ^ 2 + 2 * q.chordWeight k := by
  classical
  let ends := q.chordBandᶜ.indicator q.chordLength
  have hi : Integrable ends := q.integrable_chordLength.indicator q.measurableSet_chordBand.compl
  have hn (y : ℝ) : 0 ≤ ends y := indicator_nonneg (fun z _ => q.chordLength_nonneg z) y
  have he : (∫ y in T, ends y) ≤ 2 * q.chordWeight k := by
    unfold UnitSquare.chordWeight
    split
    · have h := setIntegral_le_integral (s := T) hi (ae_of_all _ hn)
      exact h.trans ((integral_indicator q.measurableSet_chordBand.compl).le.trans
        q.integral_chordLength_off_band)
    · rename_i h
      have hz (y : ℝ) (hy : y ∈ T) : ends y = 0 := by
        by_cases hb : y ∈ q.chordBand
        · exact indicator_of_notMem (notMem_compl_iff.mpr hb) _
        · unfold ends
          rw [indicator_of_mem (show y ∈ q.chordBandᶜ from hb)]
          exact le_antisymm (le_of_not_gt fun hl => h ⟨small, y, mt hy, hb, hl⟩)
            (q.chordLength_nonneg y)
      rw [setIntegral_congr_fun ht hz, integral_zero, mul_zero]
  have energy := q.integrable_chordLength.const_mul (q.inclination ^ 2)
  have cost := setIntegral_le_integral (s := T) energy (ae_of_all _ fun y =>
    mul_nonneg (sq_nonneg _) (q.chordLength_nonneg y))
  rw [integral_const_mul (μ := volume), q.integral_chordLength, mul_one] at cost
  have hc := central_integrable q ft
  have bound (y : ℝ) (_ : y ∈ T) :
      q.chordLength y ≤ central q y + q.inclination ^ 2 * q.chordLength y + ends y := by
    by_cases h : y ∈ q.chordBand
    · simpa only [central, indicator_of_mem h] using
        (q.chordLength_le_one_add y).trans (le_add_of_nonneg_right (hn y))
    · simp [central, ends, h, mul_nonneg (sq_nonneg _) (q.chordLength_nonneg y)]
  have h := setIntegral_mono_on q.integrable_chordLength.integrableOn
    ((hc.add energy.integrableOn).add hi.integrableOn) ht bound
  rw [integral_add' (hc.add energy.integrableOn) hi.integrableOn,
    integral_add' hc energy.integrableOn] at h
  exact h.trans (add_le_add (add_le_add le_rfl cost) he)

/-- Any common upper bound M for the column magnitudes satisfies this estimate
if e bounds the tile-to-column errors. The first two terms measure the area of
the test rows left uncovered by the selection. No lower bound on shortening enters. -/
theorem local_peak_on :
    ∃ C > (0 : ℝ), ∀ {k n : ℕ} (P : Packing (Fin n) k k), ∀ {S : Finset (Fin n)}, ShortOn P S →
      ∀ {T A : Set ℝ} {M : ℝ} {e : Fin n → ℝ},
      MeasurableSet T → volume T ≠ ⊤ → T ⊆ middleHeights k →
      MeasurableSet A → volume A ≠ ⊤ →
      (∀ i ∈ S, ∀ y, 0 < (P.tile i).chordLength y → y ∈ A) →
      (∀ i ∈ S, (P.tile i).inclination ≤ 1 / 16) →
      0 ≤ M → (∀ i ∈ S, 0 ≤ e i) → (∀ i ∈ S, (P.tile i).inclination ≤ M + e i) →
      volume.real T ≤ k * volume.real T - (∑ i ∈ S, ∫ y in T, (P.tile i).chordLength y) +
        (∑ i ∈ S, (P.tile i).inclination ^ 2) + 2 * (∑ i ∈ S, e i) +
        2 * M * volume.real A * (C * P.waste ^ (5 / 3 : ℝ)) := by
  classical
  obtain ⟨C, pos, width⟩ := defect_width
  refine ⟨C, pos, ?_⟩
  intro k n P S hc T A M e ht ft mt ha fa cover small hm ne bound
  have hw := hc.1
  have card := charged_count ha fa cover (by positivity) (width P hw)
  have charge : ∑ i ∈ S, (P.tile i).chordWeight k ≤
      M * (volume.real A * (C * P.waste ^ (5 / 3 : ℝ))) + ∑ i ∈ S, e i := by
    have pt (i : Fin n) (hi : i ∈ S) : (P.tile i).chordWeight k ≤
        M * (if (P.tile i).chordWeight k ≠ 0 then 1 else 0) + e i := by
      split
      · rw [mul_one]
        unfold UnitSquare.chordWeight
        split
        · exact bound i hi
        · exact add_nonneg hm (ne i hi)
      · rename_i h
        simp only [not_not] at h
        rw [h, mul_zero, zero_add]
        exact ne i hi
    have h := Finset.sum_le_sum pt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left card hm) le_rfl)
  have norm (i : Fin n) (_ : i ∈ S) := central_integrable (P.tile i) ft
  have total := setIntegral_mono_on (integrable_finsetSum S norm) (integrableOn_const ft)
    ht (fun y _ => counted S hc y)
  rw [integral_finsetSum _ norm, setIntegral_const, smul_eq_mul] at total
  have h := Finset.sum_le_sum fun i hi => tile_bound ht ft mt (P.tile i) (small i hi)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  linarith only [h, charge, total]

theorem local_peak :
    ∃ C > (0 : ℝ), ∀ {k n : ℕ} (P : Packing (Fin n) k k), 0 < k → P.StrictlyCompressed →
      ∀ {S : Finset (Fin n)} {T A : Set ℝ} {M : ℝ} {e : Fin n → ℝ},
      MeasurableSet T → volume T ≠ ⊤ → T ⊆ middleHeights k →
      MeasurableSet A → volume A ≠ ⊤ →
      (∀ i ∈ S, ∀ y, 0 < (P.tile i).chordLength y → y ∈ A) →
      (∀ i ∈ S, (P.tile i).inclination ≤ 1 / 16) →
      0 ≤ M → (∀ i ∈ S, 0 ≤ e i) → (∀ i ∈ S, (P.tile i).inclination ≤ M + e i) →
      volume.real T ≤ k * volume.real T - (∑ i ∈ S, ∫ y in T, (P.tile i).chordLength y) +
        (∑ i ∈ S, (P.tile i).inclination ^ 2) + 2 * (∑ i ∈ S, e i) +
        2 * M * volume.real A * (C * P.waste ^ (5 / 3 : ℝ)) := by
  obtain ⟨C, pc, use⟩ := local_peak_on
  exact ⟨C, pc, fun P hk hc => use P (short_on hk hc _)⟩

end SquarePacking.Deficiency.StripCover
