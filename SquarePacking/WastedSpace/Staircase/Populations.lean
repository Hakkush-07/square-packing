module

public import SquarePacking.WastedSpace.Staircase
public import SquarePacking.WastedSpace.Staircase.Replacement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Prescribing the population at the larger tilt

Write L = v⁵. Up to absolute factors the target count Z can be any real
number between v⁶ and v⁷. The outer bands supply the smaller tilt. Their
end regions contribute at most O(v⁶) tiles to the larger one.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.Staircase

theorem tilt_sizes (f : Frame) {v : ℝ} (hv : 0 < v)
    (tl : 1 ≤ f.t * v ^ 2) (tu : f.t * v ^ 2 ≤ 4) (pv : f.p * v ≤ 3)
    (beta : f.β = -Real.arctan f.t) (gamma : f.γ = Real.arccos (1 - f.t)) :
    -f.β * v ^ 2 ∈ Icc (1 / 2 : ℝ) 4 ∧ f.γ * v ∈ Icc (1 : ℝ) 6 := by
  have cp : 1 / 2 ≤ f.C := by
    have d2 : f.D ≤ 2 := by nlinarith [f.Dhi, f.small, f.ht]
    linarith [mul_le_mul_of_nonneg_left d2 f.Cp.le, f.CD]
  have bp : 0 ≤ -f.β := by rw [beta,neg_neg]; exact Real.arctan_nonneg.mpr f.ht.le
  have bl := Real.sin_le bp
  rw [Real.sin_neg, f.sin_eq] at bl
  have bt : f.t / 2 ≤ -f.β := by
    change -(-f.t * f.C) ≤ -f.β at bl
    linarith [mul_le_mul_of_nonneg_left cp f.ht.le]
  have bu : -f.β ≤ f.t := by rw [beta,neg_neg]; exact Real.arctan_le_self f.ht.le
  have gl : 0 ≤ f.γ := by rw [gamma]; exact Real.arccos_nonneg _
  have gu : f.γ ≤ Real.pi / 2 := by
    rw [gamma]; exact Real.arccos_le_pi_div_two.mpr (by linarith [f.small])
  have gp : f.γ ≤ 2 * f.p := by
    have a : 1 / 2 ≤ 2 / Real.pi :=
      (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
    have b := Real.mul_le_sin gl gu
    change 2 / Real.pi * f.γ ≤ f.p at b
    linarith [mul_le_mul_of_nonneg_right a gl]
  have p2 : f.t ≤ f.p ^ 2 := by nlinarith [f.psq, f.ht, f.small]
  have pl : 1 ≤ f.p * v := by
    have e : 1 ≤ (f.p * v) ^ 2 := by
      rw [mul_pow]
      exact tl.trans (mul_le_mul_of_nonneg_right p2 (sq_nonneg v))
    nlinarith [mul_nonneg f.pnn hv.le]
  exact ⟨⟨by linarith [mul_le_mul_of_nonneg_right bt (sq_nonneg v)],
    (mul_le_mul_of_nonneg_right bu (sq_nonneg v)).trans tu⟩,
    pl.trans (mul_le_mul_of_nonneg_right (Real.sin_le gl) hv.le),
    by linarith [mul_le_mul_of_nonneg_right gp hv.le]⟩

/-- Choose the integer width by rounding the desired count divided by v³.
Both the stack count and the number of displaced grid cells are controlled. -/
private theorem core_population {v Z : ℝ} (hv : 4000000 ≤ v) (lo : v ^ 6 ≤ Z) (hi : Z ≤ v ^ 7)
    (f : Frame) (tl : 1 ≤ f.t * v ^ 2) (pv : f.p * v ≤ 3) {k : ℕ} (wide : 2 * v ^ 4 ≤ k) :
    Supplies f.angles (box k k) ((k : ℝ) ^ 2 - 40 * v ^ 3)
      (atAngle 0 ((k : ℝ) ^ 2 - 4 * Z) + atAngle f.γ (Z / 6)) := by
  have vp : 0 < v := by linarith
  have v3 : 0 < v ^ 3 := by positivity
  have v31 : 1 ≤ v ^ 3 := one_le_pow₀ (by linarith)
  have v34 : v ^ 3 ≤ v ^ 4 := by linarith [mul_le_mul_of_nonneg_right hv v3.le]
  let B := ⌈Z / v ^ 3⌉₊
  have zl : Z ≤ B * v ^ 3 := (div_le_iff₀ v3).mp (Nat.le_ceil _)
  have zp := (show 0 ≤ v ^ 6 by positivity).trans lo
  have zu : B * v ^ 3 ≤ 2 * Z := by
    have a := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg zp v3.le)) v3
    rw [add_mul, div_mul_cancel₀ _ v3.ne'] at a
    change (B : ℝ) * v ^ 3 < _ at a
    linarith [mul_le_mul_of_nonneg_right v31 v3.le]
  have bw : (B : ℝ) ≤ 2 * v ^ 4 := by apply le_of_mul_le_mul_right _ v3; linarith
  have bl : v ^ 3 ≤ B := by apply le_of_mul_le_mul_right _ v3; linarith
  obtain ⟨H,hu,patch⟩ := f.positive_patch hv tl pv bl bw
  have bk : B ≤ k := by exact_mod_cast bw.trans wide
  have hk : H ≤ k := by exact_mod_cast (show (H : ℝ) ≤ k by linarith)
  refine (patch.in_grid f.zero_mem bk hk).lower (by linarith) (add_le_add
    (atAngle_mono _ ?_) (atAngle_mono _ (by linarith)))
  linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) B)]

/-- D is the combined area of the two bands. Bounding how much of D can
lie outside the central stacks is essential when Z is as small as v⁶. -/
theorem quintic_populations {v Z : ℝ} (hv : 4000000 ≤ v) (lo : v ^ 6 ≤ Z) (hi : Z ≤ v ^ 7) :
    ∃ β γ D : ℝ, -β * v ^ 2 ∈ Icc (1 / 2 : ℝ) 4 ∧ γ * v ∈ Icc (1 : ℝ) 6 ∧
      v ^ 9 ≤ D ∧ D ≤ 4 * v ^ 9 ∧
      Supplies {0, β, γ} (box (v ^ 5) (v ^ 5)) (v ^ 10 - 1840 * v ^ 3)
        (atAngle 0 (v ^ 10 - D - 4 * Z) + atAngle γ (Z / 6) +
          atAngle β (D - 70 * v ^ 6)) := by
  have vp : 0 < v := by linarith
  obtain ⟨f,k,n,h,split,height,mh,kh,hl,hh,tl,th,mx,pv,beta,gamma,cost⟩ :=
    quintic_frame (by linarith : 2000 ≤ v)
  have hp := (show 0 ≤ v ^ 4 by positivity).trans hl
  have kp := Nat.cast_nonneg (α := ℝ) k
  have wide : 2 * v ^ 4 ≤ k := by linarith [mul_le_mul_of_nonneg_right hv (sq_nonneg (v ^ 2))]
  obtain ⟨bs,gs⟩ := tilt_sizes f vp tl th pv beta gamma
  have core := core_population hv lo hi f tl pv wide
  let cost₀ := 11 * (f.m : ℝ) ^ 2 * f.p + 50 * h * f.p
  have ends (W : ℝ) (hW : W ∈ Icc f.w (f.w + 1)) :
      Fits f.angles (f.trapezoid W h) (f.area W h - cost₀) :=
    (f.end_fits hW mh).lower (by unfold cost₀; linarith)
  have full := f.square_with_counts (by simp [Frame.angles]) core height split
    (by linarith [f.wlo,f.mlarge,f.pp]) hp kh ends
  let D := v ^ 10 - (k : ℝ) ^ 2
  have de : D = (v ^ 5 + k) * h := by
    unfold D
    linear_combination (v ^ 5 + k) * split
  have dl : v ^ 9 ≤ D := by
    rw [de]
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ v ^ 5 by positivity),
      mul_nonneg kp hp]
  have du : D ≤ 4 * v ^ 9 := by
    rw [de]
    linarith only [mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ v ^ 5 by linarith) hp,
      mul_le_mul_of_nonneg_left hh (show 0 ≤ v ^ 5 by positivity)]
  refine ⟨f.β,f.γ,D,bs,gs,dl,du,full.lower ?_ ?_⟩
  · unfold cost₀
    linarith only [cost]
  · have w : f.w ≤ (f.m : ℝ) := by linarith [f.whi,f.psmall]
    have a : 2 * (f.w + 1) + f.t * h ≤ 14 * v ^ 2 := by
      linarith only [mx,w,mul_le_mul_of_nonneg_left hh f.ht.le,
        mul_le_mul_of_nonneg_right th (sq_nonneg v), show 1 ≤ v ^ 2 by nlinarith]
    have b : (2 * (f.w + 1) + f.t * h) * h ≤ 28 * v ^ 6 := by
      linarith only [mul_le_mul_of_nonneg_right a hp, mul_le_mul_of_nonneg_left hh (sq_nonneg v)]
    unfold D
    apply add_le_add (add_le_add (atAngle_mono _ (by linarith)) le_rfl) (atAngle_mono _ ?_)
    have v36 : v ^ 3 ≤ v ^ 6 := by
      nlinarith only [sq_nonneg (v ^ 3 - 1), show 1 ≤ v ^ 3 from one_le_pow₀ (by linarith)]
    linarith only [b,v36,mul_le_mul_of_nonneg_right th (show 0 ≤ v ^ 3 by positivity),
      show 0 ≤ v ^ 6 by positivity]

end SquarePacking.WastedSpace.Staircase
