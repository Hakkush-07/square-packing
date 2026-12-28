module

public import SquarePacking.WastedSpace.BelowInteger.Trials
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bracketing the least side by testing two nearby boards
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.BelowInteger

open Filter SharpWaste SharpWaste.Spans

open FourAngles Real

variable {K n : ℕ → ℕ} {a : ℕ → ℝ} (grow : Tendsto K atTop atTop)
    (ha : ∀ᶠ i in atTop, a i ∈ Ioo (0 : ℝ) 1)
    (area : ∀ᶠ i in atTop, √(n i : ℝ) = K i + a i)
    (gap : Tendsto (fun i => (1 - a i) * (K i : ℝ) ^ (3 / 7 : ℝ)) atTop atTop)

include grow ha area gap

theorem side_upper {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ i in atTop, minimumSide (n i) - √(n i : ℝ) ≤ (1 + ε) * correction (K i) (a i) := by
  obtain ⟨ok,apart,price⟩ := trial_offset grow ha gap
    (by positivity : 0 ≤ 1 + ε) (show (1 : ℝ) / 2 ∈ Ioo 0 1 from ⟨by norm_num,by norm_num⟩)
  filter_upwards [relative_upper_on grow ok apart pe,price,ha,area,
    grow.eventually (eventually_gt_atTop 0)] with i upper bounds hi eq hk
  let k : ℝ := K i
  let v := (1 + ε) * correction (K i) (a i)
  let L := k + (a i + v)
  have pk : 0 < (K i : ℝ) := by positivity
  have nv : 0 ≤ v := mul_nonneg (by positivity) (correction_pos pk hi.2).le
  have pl : 0 ≤ L := add_nonneg pk.le (add_nonneg hi.1.le nv)
  have waste : minimumWaste L ≤ 2 * k * v := by
    apply (upper.trans (min_le_right ..)).trans
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left bounds.2 (by positivity : 0 ≤ 1 + ε)) (by positivity))
    rw [mul_assoc,← correction_area pk]
    unfold k v
    exact le_of_eq (by ring)
  have side : L = √(n i : ℝ) + v := by rw [eq,add_assoc]
  have count : n i ≤ packingNumber L L := by
    have h : (n i : ℝ) ≤ packingNumber L L := by
      change L * L - packingNumber L L ≤ _ at waste
      have pos : k ≤ √(n i : ℝ) := eq ▸ le_add_of_nonneg_right hi.1.le
      have bound := mul_le_mul_of_nonneg_right pos nv
      rw [side] at waste ⊢
      linarith only [sq_sqrt (Nat.cast_nonneg (α := ℝ) (n i)),waste,bound,sq_nonneg v]
    exact_mod_cast h
  have fits := minimumSide_le_iff.mpr ⟨pl,(nonempty_packing_iff pl pl).mpr count⟩
  exact sub_le_iff_le_add.mpr (by rw [add_comm]; exact fits.trans_eq side)

theorem side_lower {ε : ℝ} (he : ε ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ i in atTop, (1 - ε) * correction (K i) (a i) ≤ minimumSide (n i) - √(n i : ℝ) := by
  have pe := he.1
  have small := he.2
  have quarter : ε / 4 ∈ Ioo (0 : ℝ) 1 := ⟨by positivity,by linarith⟩
  obtain ⟨ok,apart,price⟩ := trial_offset grow ha gap (sub_nonneg.mpr small.le) quarter
  have large := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp grow).eventually
    (eventually_gt_atTop (2 / ε))
  filter_upwards [relative_extra_on grow ok apart quarter.1,price,ha,area,ok,large,
    grow.eventually (eventually_gt_atTop 0)] with i extra bounds hi eq live big hk
  let k : ℝ := K i
  let d := correction (K i) (a i)
  let v := (1 - ε) * d
  let L := k + (a i + v)
  have pk : 0 < (K i : ℝ) := by positivity
  have pd : 0 < d := correction_pos pk hi.2
  have nv : 0 ≤ v := mul_nonneg (sub_nonneg.mpr small.le) pd.le
  have side : L = √(n i : ℝ) + v := by rw [eq,add_assoc]
  have more : K i ^ 2 < n i := by
    have h : (K i : ℝ) ^ 2 < n i := (lt_sqrt pk.le).mp (by rw [eq]; linarith [hi.1])
    exact_mod_cast h
  by_contra! bad
  have less : minimumSide (n i) ≤ L := by rw [side,add_comm]; exact (sub_lt_iff_lt_add.mp bad).le
  obtain ⟨_,⟨P⟩⟩ := minimumSide_le_iff.mp less
  have lo : (1 - ε / 4) * (1 - ε / 4) * (2 * k * d) ≤ P.waste := by
    unfold d k
    rw [correction_area pk,← mul_assoc _ (coefficientAt _),mul_assoc _ (1 - ε / 4)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bounds.1
      (by linarith : 0 ≤ 1 - ε / 4)) (by positivity)).trans (extra more P)
  have up : P.waste ≤ 2 * (k + 1) * v := by
    have cap : L + √(n i : ℝ) ≤ 2 * (k + 1) := by
      unfold L k v d
      linarith only [eq,live.2,hi.2]
    rw [Packing.waste,Fintype.card_fin,side]
    rw [side] at cap
    linarith only [sq_sqrt (Nat.cast_nonneg (α := ℝ) (n i)),mul_le_mul_of_nonneg_right cap nv]
  have strict : 2 * (k + 1) * (1 - ε) < (1 - ε / 4) * (1 - ε / 4) * (2 * k) := by
    have h : 2 < k * ε := (div_lt_iff₀ pe).mp big
    linarith only [h,pe,mul_nonneg (show 0 ≤ k from pk.le) (sq_nonneg ε)]
  exact (not_lt.mpr (lo.trans up)) (by
    unfold v
    simpa only [mul_assoc] using mul_lt_mul_of_pos_right strict pd)

end SquarePacking.WastedSpace.BelowInteger
