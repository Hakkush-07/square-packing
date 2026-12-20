module

public import SquarePacking.WastedSpace.OrientationThreshold.Columns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A discrete potential for the horizontal flux

At (x,y) sum all the horizontal flux across x up to row y. Its difference
in the y direction detects tiles displaced in both coordinates.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.OrientationThreshold

variable {n : ℕ} {a B C : ℝ} (P : Packing (Fin n) a a) {T R : Table}

theorem sub_bound (t : ∀ i j, |T i j| ≤ B) (r : ∀ i j, |R i j| ≤ C) (i j : ℤ) :
    |T i j - R i j| ≤ B+C := (abs_sub ..).trans (add_le_add (t ..) (r ..))

theorem total_sub (t : ∀ i j, |T i j| ≤ B) (r : ∀ i j, |R i j| ≤ C) :
    total P (fun i j => T i j - R i j) = total P T - total P R := by
  rw [total,total,total,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [flux,flux,flux,← integral_sub (int_move _ t) (int_move _ r)]
  congr 1
  ext z
  simp only [sample,move]
  ring

theorem total_mix (A : Fin n → Table) (h : ∀ m i j, |A m i j| ≤ B) (w : Fin n → ℝ) :
    total P (fun i j => ∑ m, w m * A m i j) = ∑ m, w m * total P (A m) := by
  simp only [total,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [flux,← integral_const_mul]
  rw [← integral_finsetSum _ (fun m _ => (int_move (P.tile i) (h m)).const_mul (w m))]
  congr 1
  ext z
  simp only [sample,move,← Finset.sum_sub_distrib,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun m _ => by ring)

def wall (x : ℤ) : Table := fun i _ => if x ≤ i then 1 else 0
def wedge (x y : ℤ) : Table := fun i j => if j ≤ y then wall x i j else 0

theorem wall_le (x i j) : |wall x i j| ≤ 1 := by unfold wall;split <;> simp

theorem wedge_le (x y i j) : |wedge x y i j| ≤ 1 := by
  unfold wedge
  split
  · exact wall_le ..
  simp

theorem wall_inc (x : ℤ) : rises (wall x) := by
  intro i j
  unfold wall
  split_ifs <;> first | norm_num;done | omega

theorem total_pos (small : ∀ i, (P.tile i).inclination ≤ 1 / 1000) (inc : rises T) :
    0 ≤ total P T := Finset.sum_nonneg (fun i _ => flux_pos (small i) inc)

def potential (x y : ℤ) := total P (wedge x y)

theorem potential_le {k : ℕ} {ε : ℝ} (P : Packing (Fin n) (k + ε) (k + ε))
    (he : 0 < ε) (ht : ε ≤ 1 / 1000) (small : ∀ i, (P.tile i).inclination ≤ 1 / 1000)
    (x y : ℤ) : |potential P x y| ≤ cost P ε := by
  have sum := balance P he ht small (wall_le x)
  have z : across P (wall x) = 0 := by simp [across,changeRow,wall]
  rw [z,add_zero,one_mul] at sum
  have inc : rises (wedge x y) := by
    intro i j
    unfold wedge
    split
    · exact wall_inc x i j
    exact le_rfl
  have h : rises (fun i j => wall x i j - wedge x y i j) := by
    intro i j
    simp only [wedge]
    split
    · simp
    simpa only [sub_zero] using wall_inc x i j
  have u := total_pos P small h
  rw [total_sub P (wall_le x) (wedge_le x y),sub_nonneg] at u
  rw [potential,abs_of_nonneg (total_pos P small inc)]
  exact u.trans ((le_abs_self _).trans sum)

theorem wedge_diff (x y : ℤ) :
    rises (fun i j => wedge x y i j - wedge x (y-1) i j) := by
  intro i j
  unfold wedge
  by_cases e : j ≤ y-1
  · simp [e,show j ≤ y by omega]
  simp only [ite_eq_right e,sub_zero]
  split
  · exact wall_inc x i j
  exact le_rfl

theorem potential_inc (small : ∀ i, (P.tile i).inclination ≤ 1 / 1000) :
    rises (fun x y => potential P y x) := by
  intro y x
  have h := total_pos P small (wedge_diff x y)
  rwa [total_sub P (wedge_le x y) (wedge_le x (y-1)),sub_nonneg] at h

theorem potential_gain (small : ∀ i, (P.tile i).inclination ≤ 1 / 1000) (m : Fin n)
    (f : ¬ nearGridLine (P.tile m)) :
    let x := edge (P.tile m).center.1
    let y := edge (P.tile m).center.2
    1 / 20000 ≤ potential P x y - potential P x (y-1) := by
  intro x y
  rw [potential,potential,← total_sub P (wedge_le x y) (wedge_le x (y-1))]
  apply le_trans _ (Finset.single_le_sum
    (f := fun i => flux (P.tile i) (fun u v => wedge x y u v - wedge x (y-1) u v))
    (fun i _ => flux_pos (small i) (wedge_diff x y)) (Finset.mem_univ m))
  apply le_trans _ (flux_gain (small m) (wedge_diff x y) f)
  change 1 / 20000 ≤ (wedge x y x y - wedge x (y-1) x y -
    (wedge x y (x-1) y - wedge x (y-1) (x-1) y))/20000
  simp [wedge,wall,show ¬ x ≤ x-1 by omega,show ¬ y ≤ y-1 by omega]

theorem count_le (small : ∀ i, (P.tile i).inclination ≤ 1 / 1000) (t : ℝ) :
    ((exceptionalTiles P t).card : ℝ) ≤ 400000000 *
      total (mirror P) (fun x y => potential P y x) := by
  classical
  let F i := flux (P.tile i).swapAxes (fun x y => potential P y x)
  have nn (i) : 0 ≤ F i :=
    flux_pos (by rw [swap_inclination]; exact small i) (potential_inc P small)
  have ge (i) (hi : i ∈ exceptionalTiles P t) : 1 ≤ 400000000 * F i := by
    have far := (Finset.mem_filter.mp hi).2.2
    have h : ¬ nearGridLine (P.tile i).swapAxes := fun z => far (Or.symm z)
    have z := flux_gain (q := (P.tile i).swapAxes) (by rw [swap_inclination];exact small i)
      (potential_inc P small) h
    have g := potential_gain P small i far
    dsimp only at g
    apply le_trans _ (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℝ) ≤ 400000000))
    simp only [UnitSquare.swapAxes,Prod.fst_swap,Prod.snd_swap]
    linarith only [g]
  have est := Finset.sum_le_sum ge
  rw [Finset.sum_const,nsmul_eq_mul,mul_one,← Finset.mul_sum] at est
  exact est.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun i _ _ => nn i)) (by norm_num))

end SquarePacking.WastedSpace.OrientationThreshold
