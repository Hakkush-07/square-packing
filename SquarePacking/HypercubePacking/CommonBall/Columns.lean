module

public import SquarePacking.HypercubePacking.CommonBall.Companion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing the column estimates

Reflect rows so that the distinguished column x is nonnegative. A linear
majorant on each half-line bounds each weighted second moment directly.
For an exceptional pair we apply it twice, putting the excess on just
one of the two entries at a time.
-/

@[expose] public section
noncomputable section

open Finset

namespace SquarePacking.HypercubePacking.CommonBall

variable {d : ℕ}

namespace Frame

variable (U : Frame d)

def mass (x y : Fin d) : ℝ := (∑ i, U.a i x * |U.a i y|) / 2

def moment (x y : Fin d) : ℝ := ∑ i, U.a i x * U.a i y ^ 2

/-- The budget of the distinguished column is one. -/
def excess (x y : Fin d) : ℝ :=
  U.moment x y - if y = x then 1 else (25 / 19) * U.mass x y

variable {x y : Fin d}

theorem entry_le (i j : Fin d) : |U.a i j| ≤ 1 := by
  have h := single_le_sum (s := univ) (f := fun k => U.a k j ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [U.col] at h
  nlinarith only [h, sq_abs (U.a i j)]

private theorem diagonal (hx : ∀ i, 0 ≤ U.a i x) {c : ℝ} (hc : ∀ i, |U.a i x| ≤ c) :
    U.moment x x ≤ c := by
  have h := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_right
    ((abs_of_nonneg (hx i)).symm.le.trans (hc i)) (sq_nonneg (U.a i x))
  rwa [← mul_sum, U.col, mul_one] at h

private theorem majorant (v R b c : ℝ) (hp : v ≤ R / 2 + b + c) (hn : -v ≤ R / 2 - b + c) :
    v ^ 2 ≤ R / 2 * |v| + b * v + c*|v| := by
  rcases le_total 0 v with h | h
  · rw [abs_of_nonneg h]
    linarith only [mul_le_mul_of_nonneg_right hp h]
  · rw [abs_of_nonpos h]
    linarith only [mul_le_mul_of_nonneg_right hn (neg_nonneg.mpr h)]

private theorem moment_le (hx : ∀ i, 0 ≤ U.a i x) (hxy : x ≠ y)
    (R b : ℝ) (f : Fin d → ℝ)
    (h : ∀ i, U.a i y ^ 2 ≤ R / 2 * |U.a i y| + b * U.a i y + f i) :
    U.moment x y ≤ R * U.mass x y + ∑ i, U.a i x * f i := by
  have hsum := sum_le_sum (s := univ) fun i _ => calc
    U.a i x * U.a i y ^ 2 ≤
        U.a i x * (R / 2 * |U.a i y| + b * U.a i y + f i) :=
      mul_le_mul_of_nonneg_left (h i) (hx i)
    _ = R / 2 * (U.a i x * |U.a i y|) + b * (U.a i x * U.a i y) + U.a i x * f i := by ring
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, U.cols hxy] at hsum
  unfold moment mass
  linarith only [hsum]

private theorem regular (hx : ∀ i, 0 ≤ U.a i x) (hxy : x ≠ y)
    {R : ℝ} (hR : 1 ≤ R) (h : U.SpanLE y R) : U.moment x y ≤ R * U.mass x y := by
  have : Nonempty (Fin d) := ⟨x⟩
  obtain ⟨j, _, hj⟩ := exists_max_image univ (fun i => U.a i y) univ_nonempty
  have hr (i) : U.a i y ≥ U.a j y - R := by
    have hi := abs_le.mp (U.entry_le i y)
    have hu := abs_le.mp (U.entry_le j y)
    rcases le_or_gt 0 (U.a i y) with hp | hp
    · linarith
    rcases le_or_gt (U.a j y) 0 with hn | hn
    · linarith
    have ha := h j i (mul_neg_of_pos_of_neg hn hp)
    linarith [le_abs_self (U.a j y), neg_le_abs (U.a i y)]
  have hu := U.moment_le hx hxy R (U.a j y - R / 2) (fun _ => 0) fun i => by
    simpa only [zero_mul] using majorant (U.a i y) R (U.a j y - R / 2) 0
      (by linarith only [hj i (mem_univ _)]) (by linarith only [hr i])
  simpa using hu

private theorem exceptional (hx : ∀ i, 0 ≤ U.a i x) (hxy : x ≠ y)
    {i k : Fin d} (hik : i ≠ k) (hopp : U.a i y * U.a k y < 0)
    (hk : 0.398 < |U.a k y|) (hk' : |U.a k y| < 0.918)
    (hpair : 0.865 < |U.a i y| ^ 2 + |U.a k y| ^ 2)
    (hadd : |U.a i y| + |U.a k y| ≤ 25 / 19 + 0.099) :
    U.excess x y ≤ 0.099 * (U.a i x * |U.a i y|) := by
  let b := if 0 ≤ U.a k y then U.a k y - 25 / 38 else U.a k y + 25 / 38
  let f (l : Fin d) := if l = i then 0.099 * |U.a l y| else 0
  have h (l) : U.a l y ^ 2 ≤ 25 / 19 / 2 * |U.a l y| + b * U.a l y + f l := by
    by_cases hl : l = i
    · subst l
      simp only [f, ite_true]
      apply majorant
      all_goals
        unfold b
        split_ifs with h
        · have hi : U.a i y ≤ 0 := by
            by_contra! hp
            exact (not_lt.mpr (mul_nonneg hp.le h)) hopp
          rw [abs_of_nonneg h] at hadd hk
          linarith only [hadd, hk, hi, neg_le_abs (U.a i y)]
        · have hi : 0 ≤ U.a i y := by
            by_contra! hp
            exact (not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos hp.le (le_of_not_ge h))) hopp
          rw [abs_of_nonpos (le_of_not_ge h)] at hadd hk
          linarith only [hadd, hk, hi, le_abs_self (U.a i y)]
    simp only [f, ite_eq_right hl]
    have h0 : U.a l y ≤ 25 / 19 / 2 + b ∧ -U.a l y ≤ 25 / 19 / 2 - b := by
      by_cases he : l = k
      · subst l
        unfold b
        split_ifs <;> constructor <;> norm_num <;> linarith
      have ha : |U.a l y| ≤ 0.37 := by nlinarith only [hpair, U.other_sq hik hl he y]
      unfold b
      split_ifs with h
      · rw [abs_of_nonneg h] at hk hk'
        constructor <;> linarith only [hk, hk', (abs_le.mp ha).1, (abs_le.mp ha).2]
      · rw [abs_of_nonpos (le_of_not_ge h)] at hk hk'
        constructor <;> linarith only [hk, hk', (abs_le.mp ha).1, (abs_le.mp ha).2]
    simpa only [zero_mul] using majorant (U.a l y) (25 / 19) b 0
      (by linarith only [h0.1]) (by linarith only [h0.2])
  have hu := U.moment_le hx hxy (25 / 19) b f h
  simp only [f, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true] at hu
  rw [excess, ite_eq_right hxy.symm]
  linarith only [hu]

private theorem mass_pair (hx : ∀ i, 0 ≤ U.a i x) {i k z : Fin d} (hxz : x ≠ z)
    (hik : i ≠ k) (hs : 0 < U.a i z * U.a k z) :
    U.a i x * |U.a i z| + U.a k x * |U.a k z| ≤ U.mass x z := by
  unfold mass
  rcases mul_pos_iff.mp hs with ⟨hi, hk⟩ | ⟨hi, hk⟩
  · have h := two_le_sum (fun j => U.a j x * (|U.a j z| + U.a j z))
      (fun j => mul_nonneg (hx j) (neg_le_iff_add_nonneg.mp (neg_le_abs _))) hik
    simp only [mul_add, sum_add_distrib, U.cols hxz, abs_of_pos hi, abs_of_pos hk] at h
    rw [abs_of_pos hi, abs_of_pos hk]
    linarith only [h]
  · have h := two_le_sum (fun j => U.a j x * (|U.a j z| - U.a j z))
      (fun j => mul_nonneg (hx j) (sub_nonneg.mpr (le_abs_self _))) hik
    simp only [mul_sub, sum_sub_distrib, U.cols hxz, abs_of_neg hi, abs_of_neg hk] at h
    rw [abs_of_neg hi, abs_of_neg hk]
    linarith only [h]

private theorem cancel (hx : ∀ i, 0 ≤ U.a i x) (hxy : x ≠ y)
    {i k z : Fin d} (hik : i ≠ k) (hopp : U.a i y * U.a k y < 0)
    (htu : |U.a i y| ≤ |U.a k y|) (hbig : 25 / 19 < |U.a i y| + |U.a k y|)
    (hc : U.Companion i k y z) : U.excess x y + U.excess x z ≤ 0 := by
  obtain ⟨ht, ht', hu, hu', _, hpair, hadd⟩ := pair_bounds (abs_nonneg _) htu hbig (U.pair_sq hik y)
  have hi := U.exceptional hx hxy hik hopp (ht.trans_le htu) hu' hpair hadd
  by_cases he : z = x
  · subst z
    have h := U.diagonal hx hc.small
    have ha : U.a i x ≤ 1 := (le_abs_self _).trans (U.entry_le ..)
    have hm := mul_le_mul ha ht'.le (abs_nonneg _) zero_le_one
    have hd : U.excess x x = U.moment x x - 1 := by simp [excess]
    linarith only [h, ha, hm, hi, hd]
  have hk := U.exceptional hx hxy hik.symm (by rwa [mul_comm]) ht (htu.trans_lt hu')
    (by rwa [add_comm]) (by rwa [add_comm])
  let m := min (U.a i x * |U.a i y|) (U.a k x * |U.a k y|)
  have hm : 0 ≤ m := le_min (mul_nonneg (hx _) (abs_nonneg _)) (mul_nonneg (hx _) (abs_nonneg _))
  have hb : U.excess x y ≤ 0.099 * m := by
    unfold m
    rcases min_choice (U.a i x * |U.a i y|) (U.a k x * |U.a k y|) with h | h
    · rwa [h]
    · rwa [h]
  obtain ⟨R, hR, hR', hspan, hgain⟩ := hc.gain
  have hg := hgain _ _ m (hx i) (hx k) hm (min_le_left ..) (min_le_right ..)
  have hp := mul_le_mul_of_nonneg_left (U.mass_pair hx (Ne.symm he) hik hc.same)
    (sub_nonneg.mpr hR')
  have hz := U.regular hx (Ne.symm he) hR hspan
  have hz' : U.excess x z = U.moment x z - 25 / 19 * U.mass x z := by simp [excess, he]
  linarith only [hb, hg, hp, hz, hz']

/-- A column with a positive excess has a witness pair and a compensating column. -/
private theorem allocation (hx : ∀ i, 0 ≤ U.a i x) (he : 0 < U.excess x y) :
    ∃ z, U.excess x y + U.excess x z ≤ 0 ∧
      ∃ i k, 0.398 < |U.a i y| ∧ U.Companion i k y z := by
  have hxy : x ≠ y := by
    rintro rfl
    have h := U.diagonal hx (fun i => U.entry_le i x)
    simp only [excess, ite_true] at he
    linarith
  have hns : ¬U.SpanLE y (25 / 19) := by
    intro h
    have ha := U.regular hx hxy (by norm_num) h
    rw [excess, ite_eq_right hxy.symm] at he
    linarith
  unfold SpanLE at hns
  push Not at hns
  obtain ⟨i, k, hopp, hbig⟩ := hns
  have aux (j l : Fin d) (ho : U.a j y * U.a l y < 0) (ht : |U.a j y| ≤ |U.a l y|)
      (hb : 25 / 19 < |U.a j y| + |U.a l y|) :
      ∃ z, U.excess x y + U.excess x z ≤ 0 ∧
        ∃ i k, 0.398 < |U.a i y| ∧ U.Companion i k y z := by
    have hjl : j ≠ l := by rintro rfl; nlinarith only [ho, sq_nonneg (U.a j y)]
    obtain ⟨z, hc⟩ := U.exists_companion hjl ho ht hb
    exact ⟨z, U.cancel hx hxy hjl ho ht hb hc, j, l,
      (pair_bounds (abs_nonneg _) ht hb (U.pair_sq hjl y)).1, hc⟩
  rcases le_total |U.a i y| |U.a k y| with h | h
  · exact aux i k hopp h hbig
  · exact aux k i (by rwa [mul_comm]) h (by rwa [add_comm])

private theorem unique_source {z y' : Fin d}
    (h : ∃ i k, 0.398 < |U.a i y| ∧ U.Companion i k y z)
    (h' : ∃ i k, 0.398 < |U.a i y'| ∧ U.Companion i k y' z) : y = y' := by
  obtain ⟨i, k, hi, hc⟩ := h
  obtain ⟨j, l, _, hc'⟩ := h'
  have hrow : i = j ∨ i = l := by
    by_contra hn
    linarith only [hc'.other i (not_or.mp hn).1 (not_or.mp hn).2, hc.first]
  by_contra hy
  have ht := U.le_tail i hy hc.ne
  rcases hrow with rfl | rfl
  · linarith only [hi, ht, hc'.tails.1]
  · linarith only [hi, ht, hc'.tails.2]

theorem sum_excess_nonpos (hx : ∀ i, 0 ≤ U.a i x) : ∑ y, U.excess x y ≤ 0 := by
  classical
  let P := univ.filter fun y => 0 < U.excess x y
  have pos {y} (h : y ∈ P) : 0 < U.excess x y := (mem_filter.mp h).2
  have : Nonempty (Fin d) := ⟨x⟩
  choose! f hf using fun y (h : y ∈ P) => U.allocation hx (pos h)
  have inj : Set.InjOn f P := by
    intro a ha b hb he
    have h := (hf a ha).2
    rw [he] at h
    exact U.unique_source h (hf b hb).2
  have disj : Disjoint P (P.image f) := by
    rw [disjoint_left]
    intro z hz hm
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hm
    linarith only [pos hz, pos hy, (hf y hy).1]
  calc
    _ ≤ ∑ y ∈ P ∪ P.image f, U.excess x y := by
      apply sum_le_sum_of_subset_of_nonpos (subset_univ _)
      intro y _ h
      exact le_of_not_gt fun hy => h (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hy⟩))
    _ ≤ 0 := by
      rw [sum_union disj, sum_image inj, ← sum_add_distrib]
      exact sum_nonpos fun y h => (hf y h).1

/-- The weighted slack in the walls, valid simultaneously for every admissible side. -/
theorem slack (hx : ∀ i, 0 ≤ U.a i x) {L : ℝ} (hL : L ≤ 38 / 25) :
    ∑ i, U.a i x * (L - ∑ j, |U.a i j|) ≤ L - 1 := by
  have hsum : ∑ y, U.moment x y = ∑ i, U.a i x := by
    unfold moment
    rw [sum_comm]
    simp only [← mul_sum, U.row, mul_one]
  have hm : U.mass x x = 1 / 2 := by
    unfold mass
    simp only [abs_of_nonneg (hx _), ← sq, U.col]
  have hs : 1 ≤ ∑ i, U.a i x := by
    rw [← U.col x]
    apply sum_le_sum
    intro i _
    rw [sq]
    exact mul_le_of_le_one_right (hx i) ((le_abs_self _).trans (U.entry_le i x))
  have hcost : ∑ y, U.excess x y =
      (∑ i, U.a i x) - (25 / 19 * (∑ y, U.mass x y) + (1 - 25 / 19 * (1 / 2))) := by
    unfold excess
    rw [sum_sub_distrib, hsum, mul_sum]
    congr 1
    calc
      _ = ∑ y, (25 / 19 * U.mass x y + if y = x then 1 - 25 / 19 * (1 / 2) else 0) := by
        apply sum_congr rfl
        intro y _
        by_cases hy : y = x
        · subst y; norm_num [hm]
        · simp [hy]
      _ = _ := by rw [sum_add_distrib]; simp
  have hw : ∑ i, U.a i x * (L - ∑ j, |U.a i j|) =
      (∑ i, U.a i x) * L - 2 * ∑ y, U.mass x y := by
    simp only [mass, mul_sub, sum_sub_distrib, ← sum_mul, ← sum_div]
    simp_rw [mul_sum]
    rw [sum_comm (f := fun i j => U.a i x * |U.a i j|)]
    ring
  linarith only [U.sum_excess_nonpos hx, hcost, hw,
    mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hs)]

end Frame
end SquarePacking.HypercubePacking.CommonBall
