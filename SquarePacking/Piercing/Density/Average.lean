module

public import SquarePacking.Piercing.Density.Translation
public import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.Tactic.Finiteness

/-! # Averaging periodic piercing sets over translations

Count the indexed marks in a fixed box after a common translation. Each
translate still pierces every tile, even if some of the representatives
belong to the same orbit. Integrating over a fundamental domain gives one
box volume per representative.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing

open HypercubePacking MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- If infinitely many indices land in the box, their contribution already
dominates any finite bound. Otherwise their images form a finite cover. -/
private theorem count_in_box {α : Type*} (mark : α → HypercubePacking.Point d) (L : ℝ)
    (hit : ∀ q : UnitCube d, ∃ i, mark i ∈ q.closedTile) :
    (closedNumber d L : ℝ≥0∞) ≤
      ∑' i, (container d L).indicator (fun _ => (1 : ℝ≥0∞)) (mark i) := by
  classical
  let A := mark ⁻¹' container d L
  obtain ⟨T, hT, hc⟩ : ∃ T : Finset α, ↑T ⊆ A ∧ closedNumber d L ≤ T.card := by
    rcases A.finite_or_infinite with h | h
    · refine ⟨h.toFinset, h.coe_toFinset.subset, ?_⟩
      rw [← Fintype.card_coe]
      apply closedNumber_le_of_cover (fun i : h.toFinset => mark i.val)
      intro q hq
      obtain ⟨i, hi⟩ := hit q
      exact ⟨⟨i, h.mem_toFinset.mpr (hq hi)⟩, hi⟩
    · obtain ⟨T, hT, hc⟩ := h.exists_subset_card_eq (closedNumber d L)
      exact ⟨T, hT, hc.ge⟩
  apply le_trans _ (sum_le_tsum T)
  calc
    _ ≤ (T.card : ℝ≥0∞) := by exact_mod_cast hc
    _ = ∑ _i ∈ T, (1 : ℝ≥0∞) := by simp
    _ = _ := Finset.sum_congr rfl fun i hi =>
      (Set.indicator_of_mem (show mark i ∈ container d L from hT hi) (fun _ => (1 : ℝ≥0∞))).symm

/-- A periodic cover bounds every finite-box piercing density. Only
countability and a fundamental domain of finite positive volume are used. -/
theorem closedNumber_le_periodic
    (H : AddSubgroup (HypercubePacking.Point d)) [Countable H]
    (F : Set (HypercubePacking.Point d)) (hF : IsAddFundamentalDomain H F volume)
    (hp : 0 < volume F) (hf : volume F < ⊤)
    (S : Finset (HypercubePacking.Point d))
    (hit : ∀ q : UnitCube d, ∃ p ∈ S, ∃ v : H, p + (v : HypercubePacking.Point d) ∈ q.closedTile)
    {L : ℝ} (hl : 1 ≤ L) :
    (closedNumber d L : ℝ) / L ^ d ≤ (S.card : ℝ) / (volume F).toReal := by
  let f := (container d L).indicator (fun _ => (1 : ℝ≥0∞))
  let mark (i : S × H) (t : HypercubePacking.Point d) := i.1.val + (i.2.val + t)
  have measurable (i : S × H) : Measurable (fun t => f (mark i t)) := by
    have h : Measurable f := measurable_const.indicator measurableSet_Icc
    exact h.comp (measurable_const.add (measurable_const.add measurable_id))
  have pointwise (t : HypercubePacking.Point d) :
      (closedNumber d L : ℝ≥0∞) ≤ ∑' i, f (mark i t) := by
    apply count_in_box (fun i => mark i t)
    intro q
    obtain ⟨p, hS, v, hv⟩ := hit (q.translate (-t))
    rw [UnitCube.mem_translate_closed, sub_neg_eq_add, add_assoc] at hv
    exact ⟨(⟨p, hS⟩, v), hv⟩
  have total : (closedNumber d L : ℝ≥0∞) * volume F ≤
      (S.card : ℝ≥0∞) * volume (container d L) := by
    calc
      _ = ∫⁻ _ in F, (closedNumber d L : ℝ≥0∞) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ t in F, ∑' i, f (mark i t) := lintegral_mono pointwise
      _ = ∑' i, ∫⁻ t in F, f (mark i t) :=
        lintegral_tsum fun i => (measurable i).aemeasurable
      _ = ∑' _p : S, volume (container d L) := by
        rw [tsum_prod']
        refine tsum_congr fun p => ?_
        calc
          _ = ∫⁻ t, f (p.val + t) := (hF.lintegral_eq_tsum'' (fun t => f (p.val + t))).symm
          _ = ∫⁻ t, f t := lintegral_add_left_eq_self f p.val
          _ = _ := by
            unfold f
            rw [lintegral_indicator_const (show MeasurableSet (container d L) from
              measurableSet_Icc), one_mul]
      _ = _ := by simp [tsum_fintype]
  rw [volume_container] at total
  have hL : 0 < L := zero_lt_one.trans_le hl
  apply (div_le_div_iff₀ (pow_pos hL d) (ENNReal.toReal_pos hp.ne' hf.ne)).mpr
  have h := ENNReal.toReal_mono (by finiteness) total
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hL.le] using h

end SquarePacking.Piercing
