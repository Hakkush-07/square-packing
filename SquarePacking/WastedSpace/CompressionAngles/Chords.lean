module

public import SquarePacking.WastedSpace.TwoOrientationBelow.Sections
public import SquarePacking.WastedSpace.TiltCounts
public import SquarePacking.WastedSpace.TiltScales.Bands
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The cost of omitting two groups in the middle-height test -/

@[expose] public section
noncomputable section

open Filter

namespace SquarePacking.WastedSpace.CompressionAngles

open Chords MeasureTheory

/-- Discard the steep tiles by projecting their union. Charge the
intermediate inclinations individually and the lowest ones by phase. -/
theorem selected :
    ∃ C K δ : ℝ, 0 < C ∧ 0 < K ∧ 0 < δ ∧
    ∀ {k n : ℕ} (P : Packing (Fin n) k k), P.StrictlyCompressed →
    ∀ {a b t : ℝ}, 0 ≤ a → 0 < b → 0 < t → t ≤ δ →
      (k : ℝ) / 2 ≤ P.waste + 257 * P.angularEnergy +
        2 * (a * k * (C * (P.waste / t + P.smallAngleEnergy (K * t))) +
          P.tiltBand a b * b) + C * P.waste / b := by
  obtain ⟨D, K, δ, hD, hK, hd, width⟩ := exists_real_phaseDefect_section_bound
  obtain ⟨J, hJ, projection⟩ := exists_projection
  let C := max D J
  have hp : 0 < C := lt_max_of_lt_left hD
  refine ⟨C, K, δ, hp, hK, hd, ?_⟩
  intro k n P hc a b t ha hb ht td
  have hk := Nat.cast_nonneg (α := ℝ) k
  have he := P.waste_nonneg hk hk
  obtain ⟨H, _, iH, pos, dom, total⟩ := projection P hk 0 (by norm_num)
  let low := Finset.univ.filter fun i => (P.tile i).inclination ≤ a
  let mid := Finset.univ.filter fun i => a < (P.tile i).inclination ∧ (P.tile i).inclination ≤ b
  have paid (i) (y) (h : ((P.tile i).chordSection y).Nonempty) :
      i ∈ low ∪ mid ∨ 1 ≤ H y / b := by
    by_cases l : (P.tile i).inclination ≤ a
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l⟩))
    by_cases m : (P.tile i).inclination ≤ b
    · exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, not_le.mp l, m⟩))
    right
    apply (one_le_div hb).mpr
    apply (not_le.mp m).le.trans (dom i y ?_)
    obtain ⟨x, hx⟩ := h
    exact ⟨x, by simpa [cut, shear, UnitSquare.chordSection] using hx⟩
  obtain ⟨u, hu, lt, tiles⟩ := hc
  let Q : Packing (Fin n) u k := ⟨P.tile, tiles, P.disjoint⟩
  have disj : Disjoint low mid := Finset.disjoint_left.mpr fun i l m =>
    (not_lt.mpr (Finset.mem_filter.mp l).2) (Finset.mem_filter.mp m).2.1
  have raw := P.height_le_chordWeight_of_selection (m := k) (k := k) hk le_rfl
    (fun y => (Q.sum_chordLength_le_width hu.le y).trans_lt lt) (low ∪ mid)
    (iH.div_const b) (fun y => div_nonneg (pos y) hb.le) paid
  rw [Finset.sum_union disj, integral_div, sub_sub_cancel, mul_one] at raw
  have es := P.smallAngleEnergy_nonneg (K * t)
  have costs := TwoOrientationBelow.weight_bound P (m := k) hk low ha
    (show 0 ≤ C * (P.waste / t + P.smallAngleEnergy (K * t)) by positivity)
    (fun _ h => (Finset.mem_filter.mp h).2) fun y hy =>
      (width P hk hk .vertical ht td hy).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
  have other : ∑ i ∈ mid, (P.tile i).chordWeight k ≤ (P.tiltBand a b : ℝ) * b := by
    change _ ≤ (mid.card : ℝ) * b
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i hi => ?_
    unfold UnitSquare.chordWeight
    split
    · exact (Finset.mem_filter.mp hi).2.2
    · exact hb.le
  exact raw.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add costs other) (by norm_num)))
    (div_le_div_of_nonneg_right
      (total.trans (mul_le_mul_of_nonneg_right (le_max_right ..) he)) hb.le))

end SquarePacking.WastedSpace.CompressionAngles
