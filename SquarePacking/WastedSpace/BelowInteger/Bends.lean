module

public import SquarePacking.WastedSpace.BelowInteger.Panels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Packing up to finitely many bends

A change of slope b at height t adds b times the positive part of y-t
to the width. Signed changes include the final clipping of a tilted block.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.WastedSpace.BelowInteger

open Staircase

variable {ι : Type*} [Fintype ι]

private def active (b t x : ℝ) := if t ≤ x then b else 0

private theorem bend_error (b t : ℝ) {x y z : ℝ} (xy : x ≤ y) (yz : y ≤ z) :
    |b * max (y - t) 0 - b * max (x - t) 0 - active b t x * (y - x)| ≤
      (active |b| t z - active |b| t x) * (y - x) := by
  by_cases left : t ≤ x
  · simp only [active,ite_eq_left left,ite_eq_left (left.trans (xy.trans yz)),
      max_eq_left (sub_nonneg.mpr left),max_eq_left (sub_nonneg.mpr (left.trans xy))]
    ring_nf
    simp
  rw [max_eq_right (sub_nonpos.mpr (not_le.mp left).le)]
  by_cases right : t ≤ z
  · simp only [active,ite_eq_right left,ite_eq_left right,mul_zero,sub_zero,zero_mul,abs_mul,
      abs_of_nonneg (le_max_right (y - t) 0)]
    exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) (abs_nonneg _)
  simp [active,left,right,max_eq_right (show y - t ≤ 0 by linarith)]

private theorem limits {a g : ℝ} (b t : ι → ℝ)
    (lo : 1 ≤ a ^ 2 * (g - ∑ i, |b i|)) (hi : a ^ 2 * (g + ∑ i, |b i|) ≤ 2)
    (w : ℝ → ℝ) (eq : ∀ y, w y = w 0 + g * y + ∑ i, b i * max (y - t i) 0)
    {x z : ℝ} (xz : x ≤ z) :
    let V := fun u => ∑ i, active |b i| (t i) u
    ∃ p, 1 ≤ a ^ 2 * p ∧ a ^ 2 * p ≤ 2 ∧ V x ≤ V z ∧
      ∀ y ∈ Icc x z, w x + p * (y - x) ≤ w y ∧
        w y ≤ w x + (p + (2 * V z - 2 * V x)) * (y - x) := by
  intro V
  let s := ∑ i, active (b i) (t i) x
  have vs : |s| ≤ V x := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    exact Finset.sum_le_sum (fun i _ => by simp [active,apply_ite abs])
  have inc : V x ≤ V z := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : t i ≤ x
    · simp [active,hi,hi.trans xz]
    simp [active,hi,ite_nonneg]
  have last : V z ≤ ∑ i, |b i| :=
    Finset.sum_le_sum fun i _ => by unfold active; split <;> simp
  have lb : g - ∑ i, |b i| ≤ g + s - (V z - V x) := by linarith [(abs_le.mp vs).1]
  have ub : g + s - (V z - V x) ≤ g + ∑ i, |b i| := by linarith [(abs_le.mp vs).2]
  refine ⟨_,lo.trans (mul_le_mul_of_nonneg_left lb (sq_nonneg a)),
    (mul_le_mul_of_nonneg_left ub (sq_nonneg a)).trans hi,inc,?_⟩
  rintro y ⟨xy,yz⟩
  have err := (Finset.abs_sum_le_sum_abs (s := Finset.univ)
    (fun i => b i * max (y - t i) 0 - b i * max (x - t i) 0 -
      active (b i) (t i) x * (y - x))).trans
        (Finset.sum_le_sum fun i _ => bend_error (b i) (t i) xy yz)
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    ← Finset.sum_mul,Finset.sum_sub_distrib] at err
  obtain ⟨l,u⟩ := abs_le.mp err
  dsimp only [V,s]
  constructor <;> linarith only [eq x,eq y,l,u]

/-- At integer height N the cost depends only on the total absolute
change in slope, even for bends at arbitrary real heights. -/
theorem bent_panels {a g : ℝ} (large : 2 ^ 34 ≤ a) (N : ℕ) (b t : ι → ℝ)
    (lo : 1 ≤ a ^ 2 * (g - ∑ i, |b i|)) (hi : a ^ 2 * (g + ∑ i, |b i|) ≤ 2)
    (w : ℝ → ℝ) (wide : 2 * a ^ 2 ≤ w 0)
    (eq : ∀ y, w y = w 0 + g * y + ∑ i, b i * max (y - t i) 0) :
    Fits univ {z : Point | 0 < z.1 ∧ z.1 < w z.2 ∧ 0 < z.2 ∧ z.2 < N}
      ((∫ y in (0 : ℝ)..N, w y) - (114 * a ^ 2 + 228 * N / a + a ^ 6 * ∑ i, |b i|)) := by
  have cont : Continuous w := by
    rw [show w = _ from funext eq]
    fun_prop
  let V := fun u : ℕ => ∑ i, active |b i| (t i) u
  refine (panels large N w cont (fun i => 2 * V i) ?_ ?_).lower ?_
  · intro i _
    have l := Nat.cast_nonneg (α := ℝ) i
    obtain ⟨p,pl,_,_,bounds⟩ := limits b t lo hi w eq l
    have pos := pos_of_mul_pos_right (zero_lt_one.trans_le pl) (sq_nonneg a)
    linarith only [wide,(bounds i ⟨l,le_rfl⟩).1,mul_nonneg pos.le l]
  · intro i j ij _ _
    obtain ⟨p,pl,pu,inc,bd⟩ := limits b t lo hi w eq
      (show (i : ℝ) ≤ j by exact_mod_cast ij)
    exact ⟨p,pl,pu,mul_le_mul_of_nonneg_left inc (by norm_num),bd⟩
  have nn : 0 ≤ V 0 := Finset.sum_nonneg fun i _ => by unfold active; split <;> simp
  have last : V N ≤ ∑ i, |b i| :=
    Finset.sum_le_sum fun i _ => by unfold active; split <;> simp
  linarith only [mul_le_mul_of_nonneg_left (show V N - V 0 ≤ ∑ i, |b i| by linarith)
    (show 0 ≤ a ^ 6 by positivity)]

/-- At an arbitrary height Y only the last partial row is discarded.
The unfilled area there is at most the width at the wide end. -/
theorem bent_wall {a g Y : ℝ} (large : 2 ^ 34 ≤ a) (height : 0 ≤ Y) (b t : ι → ℝ)
    (lo : 1 ≤ a ^ 2 * (g - ∑ i, |b i|)) (hi : a ^ 2 * (g + ∑ i, |b i|) ≤ 2)
    (w : ℝ → ℝ) (wide : 2 * a ^ 2 ≤ w 0)
    (eq : ∀ y, w y = w 0 + g * y + ∑ i, b i * max (y - t i) 0) :
    Fits univ {z : Point | 0 < z.1 ∧ z.1 < w z.2 ∧ 0 < z.2 ∧ z.2 < Y}
      ((∫ y in (0 : ℝ)..Y, w y) -
        (114 * a ^ 2 + 228 * Y / a + a ^ 6 * ∑ i, |b i| + w Y)) := by
  have pa : 0 < a := by linarith
  have cont : Continuous w := by
    rw [show w = _ from funext eq]
    fun_prop
  have mono : Monotone w := by
    intro x y h
    obtain ⟨p,pl,_,_,bounds⟩ := limits b t lo hi w eq h
    have pos := pos_of_mul_pos_right (zero_lt_one.trans_le pl) (sq_nonneg a)
    exact (le_add_of_nonneg_right (mul_nonneg pos.le (sub_nonneg.mpr h))).trans
      (bounds y ⟨h,le_rfl⟩).1
  let N := ⌊Y⌋₊
  have le : (N : ℝ) ≤ Y := Nat.floor_le height
  apply (bent_panels large N b t lo hi w wide eq).mono
  · exact fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans_le le⟩
  have tail := intervalIntegral.integral_mono_on (μ := volume) le (cont.intervalIntegrable ..)
    (intervalIntegrable_const (c := w Y)) (fun _ h => mono h.2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at tail
  have nn := (show 0 ≤ 2 * a ^ 2 by positivity).trans (wide.trans (mono height))
  have tail' := tail.trans (mul_le_of_le_one_left nn
    (by linarith only [Nat.lt_floor_add_one Y]))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (cont.intervalIntegrable 0 N) (cont.intervalIntegrable N Y)]
  linarith only [tail',div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left le (by norm_num : (0 : ℝ) ≤ 228)) pa.le]

end SquarePacking.WastedSpace.BelowInteger
