module

public import SquarePacking.WastedSpace.TiltScales.Tails.Patches
public import SquarePacking.WastedSpace.Staircase.Populations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The outer staircase and an arbitrary filling of its core -/

@[expose] public section
noncomputable section

open Filter Set

namespace SquarePacking.WastedSpace.Tails

open Staircase

/-- The smaller tilt reaches the exact endpoint. Its central stacks
survive every replacement made inside the k by k core. -/
theorem outer {v : ℝ} (hv : 4000000 ≤ v) :
    ∃ (k : ℕ) (β : ℝ), v ^ 5 / 2 ≤ k ∧ 1 ≤ |β| * v ^ 2 ∧ |β| * v ^ 2 ≤ 4 ∧
      ∀ {A : Set ℝ} {p : ℝ → ℝ}, 0 ∈ A → β ∈ A → turn β ∈ A →
      Supplies A (box k k) (k ^ 2 - 4 * v ^ 3) p →
      Supplies A (box (v ^ 5) (v ^ 5)) ((v ^ 5) ^ 2 - 1804 * v ^ 3)
        (p + atAngle β (v ^ 9 / 2)) := by
  have vp : 0 < v := by linarith
  obtain ⟨f,k,n,h,split,height,mh,kh,hl,hh,tl,th,mx,pv,beta,gamma,cost,base⟩ :=
    quintic_frame_strong (by linarith : 2000 ≤ v)
  have wide : v ^ 5 / 2 ≤ k := by
    linarith only [split,hh,mul_le_mul_of_nonneg_right hv (sq_nonneg (v ^ 2)),sq_nonneg (v ^ 2)]
  have neg : f.β < 0 := by
    linarith [pos_of_mul_pos_left (zero_lt_one.trans_le base) (sq_nonneg v)]
  have link : turn f.β = f.γ := by
    rw [turn, ite_eq_right (not_le.mpr neg), auxiliary, beta, neg_neg, Real.tan_arctan, gamma]
  refine ⟨k,f.β,wide,by rwa [abs_of_neg neg],?_,?_⟩
  · rw [abs_of_neg neg]
    exact (tilt_sizes f vp tl th pv beta gamma).1.2
  intro A p zero stack next core
  rw [link] at next
  have sub : f.angles ⊆ A := by
    exact Set.insert_subset zero (Set.insert_subset stack (Set.singleton_subset_iff.mpr next))
  let fee := 11 * (f.m : ℝ) ^ 2 * f.p + 50 * h * f.p
  have ends (W : ℝ) (hW : W ∈ Icc f.w (f.w + 1)) :
      Fits A (f.trapezoid W h) (f.area W h - fee) := by
    obtain ⟨N,g,hn,ha,hu,hd,hc⟩ := f.end_fits hW mh
    exact ⟨N,g,by unfold fee; linarith,fun i => sub (ha i),hu,hd,hc⟩
  have hp := (show 0 ≤ v ^ 4 by positivity).trans hl
  have full := f.square_with_counts stack core height split
    (by linarith [f.wlo,f.mlarge,f.pp]) hp kh ends
  refine full.lower (by unfold fee; linarith only [cost]) (add_le_add le_rfl (atAngle_mono _ ?_))
  have e : (v ^ 5) ^ 2 - (k : ℝ) ^ 2 = (v ^ 5 + k) * h := by
    linear_combination (v ^ 5 + k) * split
  have w : f.w ≤ (f.m : ℝ) := by linarith [f.whi,f.psmall]
  have a : 2 * (f.w + 1) + f.t * h ≤ 14 * v ^ 2 := by
    linarith only [mx,w,mul_le_mul_of_nonneg_left hh f.ht.le,
      mul_le_mul_of_nonneg_right th (sq_nonneg v), show 1 ≤ v ^ 2 by nlinarith]
  have b : (2 * (f.w + 1) + f.t * h) * h ≤ 28 * v ^ 6 := by
    linarith only [mul_le_mul_of_nonneg_right a hp, mul_le_mul_of_nonneg_left hh (sq_nonneg v)]
  have vp3 : 128 ≤ v ^ 3 := by
    linarith [le_self_pow₀ (show 1 ≤ v by linarith) (n := 3) (by decide)]
  rw [e]
  linarith only [b, vp3, mul_le_mul_of_nonneg_left hl (show 0 ≤ v ^ 5 by positivity),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hp,
    mul_le_mul_of_nonneg_right th (show 0 ≤ v ^ 3 by positivity),
    mul_le_mul_of_nonneg_right vp3 (show 0 ≤ v ^ 6 by positivity),
    mul_le_mul_of_nonneg_right vp3 (show 0 ≤ v ^ 3 by positivity)]

/-- Divide the auxiliary length v by F before building each patch.
The aggregate waste coefficient is absolute. -/
theorem share {F w : ℝ} (hw : 1 ≤ w) {q : ℕ} (hF : 10 * (q + 1 : ℝ) ≤ F) :
    q * (w ^ 5 / 2) ≤ (F * w) ^ 5 / 2 ∧ w ^ 5 / 2 ≤ (F * w) ^ 5 / 2 ∧
    q * (4000 * w ^ 3) ≤ 4 * (F * w) ^ 3 := by
  have hq := Nat.cast_nonneg (α := ℝ) q
  have h : 1 ≤ F := by linarith
  have a : (q : ℝ) ≤ F ^ 5 := by linarith [le_self_pow₀ h (n := 5) (by decide)]
  have b : 1000 * (q : ℝ) ≤ F ^ 3 := by
    have t := pow_le_pow_left₀ (by positivity) hF 3
    linarith [le_self_pow₀ (show 1 ≤ (q : ℝ) + 1 by linarith) (n := 3) (by decide)]
  rw [mul_pow, mul_pow]
  have wp : 0 < w := by linarith
  exact ⟨by linarith [mul_le_mul_of_nonneg_right a (pow_pos wp 5).le],
    by linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ h (n := 5)) (pow_pos wp 5).le],
    by linarith [mul_le_mul_of_nonneg_right b (pow_pos wp 3).le]⟩

end SquarePacking.WastedSpace.Tails
