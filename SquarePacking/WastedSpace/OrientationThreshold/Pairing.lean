module

public import SquarePacking.WastedSpace.OrientationThreshold.Potential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pairing the two discrete fluxes

Subtract adjacent half-column tests to put the transverse term of the
vertical flux back into the horizontal balance. Only pairs of centres
in the same unit cell remain in the quadratic error.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.OrientationThreshold

variable {n : ℕ} {a : ℝ} (P : Packing (Fin n) a a)

def strip (q : UnitSquare) : Table := fun i j =>
  wedge (col q) (row q) i j - wedge (col q + 1) (row q) i j

theorem strip_eq (q : UnitSquare) (i j : ℤ) :
    strip q i j = if col q = i ∧ j ≤ row q then 1 else 0 := by
  unfold strip wedge wall
  split_ifs <;> first | norm_num;done | omega

theorem strip_change (q r : UnitSquare) :
    changeRow q (strip r) =
      if col r = col q ∧ row r = row q then -1 else 0 := by
  rw [changeRow,strip_eq,strip_eq]
  split_ifs <;> first | norm_num;done | omega

def companion (x y : ℤ) :=
  ∑ i, cross (P.tile i).swapAxes * strip (P.tile i) x y

theorem paired :
    total P (companion P) = -across (mirror P) (fun x y => potential P y x) := by
  have eq := total_mix P (fun i => strip (P.tile i)) (B := 1)
    (fun i x y => by rw [strip_eq];split <;> simp)
    (fun i => cross (P.tile i).swapAxes)
  unfold companion
  rw [eq,across,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold strip
  rw [total_sub P (wedge_le _ _) (wedge_le _ _)]
  simp only [changeRow,mirror,potential]
  change cross (P.tile i).swapAxes * (_ - _) =
    -(cross (P.tile i).swapAxes * (total P (wedge (col (P.tile i)+1) (row (P.tile i))) -
      total P (wedge (col (P.tile i)) (row (P.tile i)))))
  ring

theorem companion_bound (small : ∀ i, (P.tile i).inclination ≤ 1 / 1000)
    {C : ℝ} (colbound : ∀ x : ℤ,
      ∑ i ∈ Finset.univ.filter (fun i => col (P.tile i) = x),
        (P.tile i).inclination ≤ C) (x y : ℤ) : |companion P x y| ≤ 8*C := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (colbound x) (by norm_num : (0:ℝ) ≤ 8))
  rw [Finset.sum_filter,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  have h := cross_le (q := (P.tile i).swapAxes) (by rw [swap_inclination];exact small i)
  rw [swap_inclination] at h
  rw [strip_eq]
  by_cases e : col (P.tile i) = x
  · simp only [e,ite_true,true_and]
    split
    · simpa using h
    simp [(P.tile i).inclination_nonneg]
  simp [e]

private theorem pair_energy (small : ∀ i, (P.tile i).inclination ≤ 1 / 1000) :
    ∑ i, ∑ j ∈ cluster P (col (P.tile i)) (row (P.tile i)),
      (P.tile i).inclination * (P.tile j).inclination ≤ 9*P.angularEnergy := by
  let S i := cluster P (col (P.tile i)) (row (P.tile i))
  let u i := (P.tile i).inclination
  have rowSum : ∑ i, ∑ _j ∈ S i, (u i)^2 ≤ 9*P.angularEnergy := by
    unfold Packing.angularEnergy
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (cluster_le P small _ _) (sq_nonneg _)
  have symm : ∑ i, ∑ j ∈ S i, (u j)^2 = ∑ i, ∑ _j ∈ S i, (u i)^2 := by
    simp only [S,cluster,Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [eq_comm]
  have pair : ∑ i, ∑ j ∈ S i, u i * u j ≤
      ∑ i, ∑ j ∈ S i, ((u i)^2 + (u j)^2)/2 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    linarith only [sq_nonneg (u i - u j)]
  apply pair.trans
  simp only [← Finset.sum_div,Finset.sum_add_distrib,symm]
  linarith only [rowSum]

theorem overlap (small : ∀ i, (P.tile i).inclination ≤ 1 / 1000) :
    |across P (companion P)| ≤ 576*P.angularEnergy := by
  apply le_trans _ (show 64*(∑ i, ∑ j ∈ cluster P (col (P.tile i)) (row (P.tile i)),
        (P.tile i).inclination * (P.tile j).inclination) ≤ 576*P.angularEnergy by
    linarith only [pair_energy P small])
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  have e : changeRow (P.tile i) (companion P) =
      ∑ j, cross (P.tile j).swapAxes * changeRow (P.tile i) (strip (P.tile j)) := by
    simp only [changeRow,companion,mul_sub,Finset.sum_sub_distrib]
  rw [e,Finset.mul_sum,cluster,Finset.sum_filter,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
  have h := cross_le (q := (P.tile j).swapAxes) (by rw [swap_inclination];exact small j)
  rw [swap_inclination] at h
  rw [strip_change]
  split
  · simp only [mul_neg,mul_one,abs_neg,abs_mul]
    exact (mul_le_mul (cross_le (small i)) h (abs_nonneg _)
      (mul_nonneg (by norm_num) (P.tile i).inclination_nonneg)).trans_eq (by ring)
  simp

/-- Discrete determinant estimate with explicit error terms. -/
theorem simultaneous :
    ∃ K > (0:ℝ), ∀ {n k : ℕ} {ε : ℝ} (P : Packing (Fin n) (k + ε) (k + ε)),
      0 < ε → ε ≤ 1 / 1000 → (∀ i, (P.tile i).inclination ≤ 1 / 1000) →
      ∀ t : ℝ, ((exceptionalTiles P t).card : ℝ) ≤
        K * (cost P ε * (cost P ε + P.waste) + P.angularEnergy) := by
  obtain ⟨C,hC,colbound⟩ := column_budget
  refine ⟨400000000 * (577+8*C),by positivity,?_⟩
  intro n k ε P he ht small t
  have ha : 0 ≤ (k:ℝ)+ε := by positivity
  have h := balance P he ht small (companion_bound P small (colbound P ha small))
  rw [paired] at h
  have v := balance (mirror P) he ht
    (by intro i;change (P.tile i).swapAxes.inclination ≤ _;rw [swap_inclination];exact small i)
    (T := fun x y => potential P y x) (fun x y => potential_le P he ht small y x)
  rw [mirror_cost] at v
  have z := overlap P small
  have a : 0 ≤ P.angularEnergy := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have b := cost_nn P ε
  have e := P.waste_nonneg ha ha
  apply (count_le P small t).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  linarith only [(abs_le.mp v).2,(abs_le.mp h).2,(abs_le.mp z).1,
    show 0 ≤ (576+8*C)*(cost P ε)^2 by positivity,
    show 0 ≤ cost P ε * P.waste by positivity,
    show 0 ≤ (1+8*C)*P.angularEnergy by positivity]

end SquarePacking.WastedSpace.OrientationThreshold
