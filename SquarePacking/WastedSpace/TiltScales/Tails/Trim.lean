module

public import SquarePacking.WastedSpace.TiltScales.Tails.Construction
public import SquarePacking.WastedSpace.TiltScales.Matching
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous counts with a prescribed number of squares -/

@[expose] public section
noncomputable section

open Filter Set

namespace SquarePacking.WastedSpace.Tails

open TiltScales

private theorem count_le {L x a : ℝ} {n : ℕ} (P : Packing (Fin n) L L)
    (hx : |x| < Real.pi / 4) (le : a ≤ |x|) :
    copies P.tile x ≤ P.tiltTail a := by
  unfold copies
  rw [Finset.sum_boole]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro i h
  obtain ⟨mem,e⟩ := Finset.mem_filter.mp h
  refine Finset.mem_filter.mpr ⟨mem,?_⟩
  obtain ⟨l,u⟩ := abs_lt.mp hx
  rw [UnitSquare.inclination,e,Real.Angle.toReal_coe_eq_self_iff.mpr
    (by constructor <;> linarith),abs_mul,abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
  linarith

theorem uses {L : ℝ} {n m : ℕ} {P : Packing (Fin n) L L}
    {A : Finset ℝ} (h : A.card ≤ m) (ha : ∀ i, (P.tile i).angle ∈ (A : Set ℝ)) :
    P.UsesAtMost m := by
  classical
  exact ⟨A.image orientation, Finset.card_image_le.trans h,
    fun i => Finset.mem_image_of_mem orientation (ha i)⟩

/-- Deleting O(L^(3/5)) tiles loses at most half of every requested
count, even if all deleted tiles belonged to the same orientation. -/
theorem prescribed {B : Finset ℝ} (valid : Valid B) (C : ℝ) :
    ∃ c > (0 : ℝ), ∀ᶠ L in atTop, ∀ n : ℕ,
      1804 * cost L ≤ L ^ 2 - n → L ^ 2 - n ≤ C * cost L →
      ∃ P : Packing (Fin n) L L, P.UsesAtMost (budget B) ∧ Sharp P B c := by
  obtain ⟨c,cp,h⟩ := construction valid
  have lim : Tendsto cost atTop atTop := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5)
  refine ⟨c / 2,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1,lim.eventually (eventually_ge_atTop (2 * C / c))]
    with L supply hl big
  intro n enough loss
  have lp := zero_lt_one.trans_le hl
  obtain ⟨A,p,card,s,counts⟩ := supply
  obtain ⟨P,ha,hp⟩ := trim s lp.le (show (n : ℝ) ≤ _ by linarith)
  refine ⟨P,uses card ha,?_⟩
  intro b hb
  obtain ⟨x,lo,hi,bound⟩ := counts b hb
  have le := (hp x).trans (count_le P hi lo)
  have small : threshold L b ^ (3 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one (threshold_pos lp _).le
      (Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr (valid b hb).1.le)) (by norm_num)
  have pos : 0 < cost L := Real.rpow_pos_of_pos lp _
  have charge := mul_le_mul_of_nonneg_right ((div_le_iff₀ cp).mp big) pos.le
  have l := mul_le_mul_of_nonneg_right le
    (Real.rpow_nonneg (threshold_pos lp b).le (3 / 2 : ℝ))
  have d := mul_le_mul_of_nonneg_left small
    (show 0 ≤ L ^ 2 - n by linarith only [enough,pos])
  linarith only [bound,l,d,loss,charge]

/-- The upper construction is independent of the fractional part. -/
theorem all_sides {B : Finset ℝ} (valid : Valid B) :
    ∃ c > (0 : ℝ), ∀ᶠ L in atTop, ∃ (n : ℕ) (P : Packing (Fin n) L L),
      P.waste ≤ 1805 * cost L ∧ P.UsesAtMost (budget B) ∧ Sharp P B c := by
  obtain ⟨c,cp,h⟩ := prescribed valid 1805
  refine ⟨c,cp,?_⟩
  filter_upwards [h,eventually_ge_atTop 1804] with L ready hl
  have h1 : 1 ≤ L := by linarith
  have p : 1 ≤ cost L := Real.one_le_rpow h1 (by norm_num)
  have sm : cost L ≤ L := by
    simpa [cost] using Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (3 / 5 : ℝ) ≤ 1)
  let n := ⌊L ^ 2 - 1804 * cost L⌋₊
  have a : (n : ℝ) ≤ L ^ 2 - 1804 * cost L := Nat.floor_le (by nlinarith)
  have b : L ^ 2 - 1804 * cost L < n + 1 := Nat.lt_floor_add_one _
  have up : L ^ 2 - n ≤ 1805 * cost L := by linarith
  obtain ⟨P,cover,counts⟩ := ready n (by linarith) up
  exact ⟨n,P,by simpa only [Packing.waste,Fintype.card_fin,sq] using up,cover,counts⟩

end SquarePacking.WastedSpace.Tails
