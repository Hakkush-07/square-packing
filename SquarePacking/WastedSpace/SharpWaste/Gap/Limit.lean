module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Deletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Strict lower limits and sharp sequences
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans Charging Filter FourAngles Topology

/-- The side, rather than just its integer part, occurs in this ratio. -/
def ratio (r : ℝ) (k : ℕ) :=
  orientationWaste 3 (k + r) / (k + r) ^ (3 / 5 : ℝ)

def StrictGap (r : ℝ) := coefficientAt r < liminf (ratio r) atTop

/-- There need be no relationship between the orientation sets on
different boards. Repeated or skipped integer parts are allowed. -/
def SharpSequence (r : ℝ) :=
  ∃ (k : ℕ → ℕ) (n : ℕ → ℕ)
    (P : ∀ i, Packing (Fin (n i)) (k i + r) (k i + r)),
    Tendsto k atTop atTop ∧ (∀ i, (P i).UsesAtMost 3) ∧
    Tendsto (fun i => (P i).waste / (k i + r) ^ (3 / 5 : ℝ)) atTop (𝓝 (coefficientAt r))

variable {r : ℝ}

theorem large_side (hr : 0 < r) :
    Tendsto (fun k : ℕ => (k : ℝ) + r) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right hr.le) tendsto_natCast_atTop_atTop

theorem bounded_ratio (hr : 0 < r) :
    IsBoundedUnder (· ≤ ·) atTop (ratio r) ∧ IsBoundedUnder (· ≥ ·) atTop (ratio r) := by
  constructor
  · apply isBoundedUnder_of_eventually_le (a := 1800)
    filter_upwards [(large_side hr).eventually (eventually_ge_atTop (2000 ^ 5))] with k big
    exact (div_le_iff₀ (by positivity : 0 < (k + r) ^ (3 / 5 : ℝ))).mpr
      (three_orientation_upper big)
  apply isBoundedUnder_of_eventually_ge (a := (0 : ℝ))
  refine Eventually.of_forall fun k => ?_
  obtain ⟨P,_⟩ := orientationPackingNumber_attained 3 (k + r)
  have eq : orientationWaste 3 (k + r) = P.waste := by simp [orientationWaste,Packing.waste]
  unfold ratio
  rw [eq]
  exact div_nonneg (P.waste_nonneg (by positivity) (by positivity)) (by positivity)

theorem lower_limit (hr : 0 < r) (hu : r < 1) :
    coefficientAt r ≤ liminf (ratio r) atTop := by
  have tests := (((matched_tests hr hu).supply hr hu).families hr).tests hr
  apply le_of_forall_lt
  intro a ha
  obtain ⟨b,ab,hb⟩ := exists_between ha
  apply ab.trans_le
  apply le_liminf_of_le (bounded_ratio hr).1.isCoboundedUnder_ge
  filter_upwards [tests.lower hu hb] with k lo
  exact lo.le.trans (div_le_div_of_nonneg_right
    (minimumWaste_le_orientationWaste _ (by positivity)) (by positivity))

/-- Selecting actual optimizers on a subsequence is enough to test the strict gap. -/
theorem strict_iff_no_sequence (hr : 0 < r) (hu : r < 1) :
    StrictGap r ↔ ¬ SharpSequence r := by
  obtain ⟨hb,hl⟩ := bounded_ratio hr
  constructor
  · rintro h ⟨k,n,P,grow,three,conv⟩
    obtain ⟨b,left,right⟩ := exists_between (show coefficientAt r < liminf (ratio r) atTop from h)
    obtain ⟨i,hi,lo⟩ := ((grow.eventually (eventually_lt_of_lt_liminf right hl)).and
      (conv.eventually (gt_mem_nhds left))).exists
    exact (hi.trans_le (div_le_div_of_nonneg_right
      (orientationWaste_le (by positivity) (P i) (three i)) (by positivity))).not_ge lo.le
  intro no
  by_contra fail
  have eq := le_antisymm (le_of_not_gt (show ¬ coefficientAt r < _ from fail)) (lower_limit hr hu)
  obtain ⟨k,conv,grow⟩ := exists_seq_tendsto_liminf hb.isCoboundedUnder_ge hl
  choose P cover using fun i => orientationPackingNumber_attained 3 ((k i : ℝ) + r)
  apply no
  refine ⟨k,_,P,grow,cover,?_⟩
  rw [eq] at conv
  simpa only [Function.comp_def,ratio,orientationWaste,Packing.waste,Fintype.card_fin] using conv

theorem margin_iff (hr : 0 < r) :
    StrictGap r ↔ ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, coefficientAt r + c ≤ ratio r k := by
  obtain ⟨hb,hl⟩ := bounded_ratio hr
  constructor
  · intro h
    obtain ⟨b,left,right⟩ := exists_between (show coefficientAt r < liminf (ratio r) atTop from h)
    refine ⟨b - coefficientAt r,sub_pos.mpr left,?_⟩
    rw [add_sub_cancel]
    exact (eventually_lt_of_lt_liminf right hl).mono (fun _ l => l.le)
  rintro ⟨c,pc,good⟩
  exact (lt_add_of_pos_right _ pc).trans_le
    (le_liminf_of_le hb.isCoboundedUnder_ge good)

end SquarePacking.WastedSpace.SharpWaste.Gap
