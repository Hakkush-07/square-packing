module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Clocks
public import SquarePacking.WastedSpace.SharpWaste.Gap.ShortWidths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Short widths from one measured phase step
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real

variable {a b h ε t : ℝ} {m n : ℕ} {U : Set ℝ} {D : ℝ → ℝ}

/-- The error of j successive advances is paid only j times. The
intermediate heights are in the band whenever the endpoints are. -/
theorem clock_sum (step : ∀ z ∈ Icc a b, z ∉ U →
    ∃ k : ℤ, |D (z + h) - D z - (1 / (m : ℝ) + k)| ≤ ε)
    (j : ℕ) {z : ℝ} (left : z ∈ Icc a b) (right : z + j * h ∈ Icc a b)
    (good : ∀ i : ℕ, i < j → z + i * h ∉ U) :
    ∃ k : ℤ, |D (z + j * h) - D z - (j / (m : ℝ) + k)| ≤ j * ε := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    have mid : z + j * h ∈ Icc a b := by
      rw [Nat.cast_succ,add_mul,one_mul] at right
      rcases le_total 0 h with p|p
      · exact ⟨left.1.trans (le_add_of_nonneg_right (by positivity)),by linarith [right.2]⟩
      exact ⟨by linarith [right.1],(add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) p)).trans left.2⟩
    obtain ⟨i,hi⟩ := ih mid (fun l hl => good l (by omega))
    obtain ⟨k,hk⟩ := step _ mid (good _ (by omega))
    refine ⟨i + k,?_⟩
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,add_div,Int.cast_add,abs_le]
    constructor <;> linarith [abs_le.mp hi,abs_le.mp hk]

private theorem slice_cover {x w : ℝ} (nx : 0 ≤ x) (hi : x < n * w) :
    ∃ i ∈ Finset.range n, 0 ≤ x - i * w ∧ x - i * w < w := by
  induction n with
  | zero => simp at hi; linarith
  | succ n ih =>
    by_cases low : x < n * w
    · obtain ⟨i,mem,h⟩ := ih low
      exact ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp mem)),h⟩
    rw [Nat.cast_succ,add_mul,one_mul] at hi
    exact ⟨n,Finset.mem_range.mpr (Nat.lt_succ_self _),sub_nonneg.mpr (not_lt.mp low),by linarith⟩

/-- Test an arbitrary short arc by dividing it into n equal parts.
The same translated exceptional set works for all the parts. -/
theorem clock_arc (pm : 0 < m) (pn : 0 < n) (ne : 0 ≤ ε)
    (small : t / n + m * ε ≤ 1 / m)
    (md : Measurable D) (nd : ∀ z, 0 ≤ D z) (mu : MeasurableSet U)
    (step : ∀ z ∈ Icc a b, z ∉ U →
      ∃ k : ℤ, |D (z + h) - D z - (1 / (m : ℝ) + k)| ≤ ε) :
    m * volume {z ∈ Icc a b | D z < t} ≤
      n * ENNReal.ofReal (b - a + 2 * m * |h|) + m * (m * volume U) := by
  let V (i : ℕ) := (fun z : ℝ => z + i * h) ⁻¹' U
  let X := ⋃ i ∈ Finset.range m, V i
  have mx : MeasurableSet X := (Finset.range m).measurableSet_biUnion fun i _ =>
    (measurable_id'.add_const _) mu
  have cx : volume X ≤ m * volume U := by
    refine (measure_biUnion_finset_le ..).trans ?_
    simp only [V,measure_preimage_add_right,Finset.sum_const,Finset.card_range,nsmul_eq_mul,le_refl]
  let w := t / n
  let S (i : ℕ) := (Icc a b \ X) ∩ {z | D z - i * w ∈ Ico 0 w}
  have sub : {z ∈ Icc a b | D z < t} ⊆ (⋃ i ∈ Finset.range n, S i) ∪ X := by
    rintro z ⟨hz,low⟩
    by_cases c : z ∈ X
    · exact .inr c
    have p : 0 < (n : ℝ) := by exact_mod_cast pn
    have bound : D z < n * w := by rw [show (n : ℝ) * w = t by unfold w; field_simp]; exact low
    obtain ⟨i,hi,hz'⟩ := slice_cover (nd z) bound
    exact .inl (mem_iUnion₂.mpr ⟨i,hi,⟨hz,c⟩,hz'⟩)
  have one (i : ℕ) : m * volume (S i) ≤ ENNReal.ofReal (b - a + 2 * m * |h|) := by
    have ms : MeasurableSet (S i) := (measurableSet_Icc.diff mx).inter
      ((md.sub_const _) measurableSet_Ico)
    apply short_widths pm a b h w (m * ε) small (fun z => D z - i * w) (S i) ms
      (fun _ h => h.1.1) (fun _ h => h.2)
    intro z hz j _ jm hj
    obtain ⟨k,ok⟩ := clock_sum step j hz.1.1 hj.1.1 (fun u hu hit =>
      hz.1.2 (mem_iUnion₂.mpr ⟨u,Finset.mem_range.mpr (hu.trans jm),hit⟩))
    refine ⟨k,?_⟩
    rw [sub_sub_sub_cancel_right]
    exact ok.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast jm.le) ne)
  apply (mul_le_mul_right ((measure_mono sub).trans ((measure_union_le ..).trans
    (add_le_add (measure_biUnion_finset_le ..) cx))) _).trans
  rw [mul_add,Finset.mul_sum]
  refine add_le_add (le_trans (Finset.sum_le_sum (fun i _ => one i)) ?_) le_rfl
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,le_refl]

end SquarePacking.WastedSpace.SharpWaste.Gap
