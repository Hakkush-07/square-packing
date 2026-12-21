module

public import SquarePacking.WastedSpace.Staircase.Replacement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A band with a prescribed small stack inclination

Write x = s² and R = v³. At the lower end of the range, v s ≥ 1 is
exactly the condition that pays for the rounding of the stack height
and the initial and final costs of the staircase blocks.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.Staircase

private theorem small_frame {s : ℝ} (sp : 0 < s) (su : s ≤ 1 / 2000) :
    ∃ f : Frame, f.β = -(s ^ 2) ∧ f.t ≤ 2 * s ^ 2 ∧
      s ^ 4 / 8 ≤ 1 - f.C ∧ 1 - f.C ≤ s ^ 2 ∧ f.m * s ^ 2 ≤ 4 ∧ f.p ≤ 2 * s ∧
      f.γ = Real.arccos (1 - Real.tan (s ^ 2)) := by
  let x := s ^ 2
  have xp : 0 < x := by unfold x; positivity
  have xu : x ≤ 1 / 4000000 := by unfold x; nlinarith
  have half : x < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have a : x / 2 ≤ Real.sin x := by
    have b : 1 / 2 ≤ 2 / Real.pi :=
      (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
    linarith [Real.mul_le_sin xp.le half.le,mul_le_mul_of_nonneg_right b xp.le]
  have b : 1 - Real.cos x ≤ x := by
    have e := Real.abs_cos_sub_cos_le 0 x
    simpa [abs_of_pos xp,abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one x))] using e
  have c : 1 / 2 ≤ Real.cos x := by linarith
  have d : x ^ 2 / 8 ≤ 1 - Real.cos x := by
    nlinarith [Real.sin_sq_add_cos_sq x,sq_nonneg (1 - Real.cos x),
      pow_le_pow_left₀ (by positivity) a 2]
  have cp : 0 < Real.cos x := by linarith
  have tl : x / 2 ≤ Real.tan x := by
    rw [Real.tan_eq_sin_div_cos,le_div_iff₀ cp]
    linarith [mul_le_mul_of_nonneg_left (Real.cos_le_one x) xp.le]
  have tu : Real.tan x ≤ 2 * x := by
    rw [Real.tan_eq_sin_div_cos,div_le_iff₀ cp]
    linarith [mul_le_mul_of_nonneg_left c xp.le, Real.sin_le xp.le]
  let f := Frame.ofSlope (Real.tan x) (by linarith) (by linarith)
  have beta : f.β = -x := by
    change -Real.arctan (Real.tan x) = -x
    rw [Real.arctan_tan (by linarith [Real.pi_pos]) half]
  have e : f.C = Real.cos x := by unfold Frame.C; rw [beta,Real.cos_neg]
  have tl' : x / 2 ≤ f.t := tl
  refine ⟨f,beta,tu,?_,by rwa [e],?_,?_,rfl⟩
  · rw [e]; unfold x at d; linarith only [d]
  · change f.m * x ≤ 4
    linarith [f.mhi, f.small, mul_le_mul_of_nonneg_right tl' (Nat.cast_nonneg (α := ℝ) f.m)]
  · nlinarith [f.psq,sq_nonneg f.t,show f.t ≤ 2 * s ^ 2 from tu]

private theorem patch_dimensions {s v : ℝ} (hv : 4000000 ≤ v)
    (sp : 0 < s) (su : s ≤ 1 / 2000) (sv : 1 ≤ v * s)
    (f : Frame) (dl : s ^ 4 / 8 ≤ 1 - f.C) (du : 1 - f.C ≤ s ^ 2) :
    ∃ (B H n : ℕ) (h : ℝ), h * f.D = n + f.t ∧
      v ^ 3 / 4 ≤ B * s ^ 2 ∧ B * s ^ 2 ≤ v ^ 3 / 2 ∧
      v ^ 3 ≤ B ∧ (B : ℝ) ≤ v ^ 5 / 2 ∧
      8 * v ^ 3 ≤ 3 * (h * s) ∧ h ≤ H ∧ (H : ℝ) * s ≤ 16 * v ^ 3 ∧
      (H : ℝ) ≤ 16 * v ^ 4 ∧ H - h ≤ s ^ 2 := by
  have vp : 0 < v := by linarith
  have R : 4 ≤ v ^ 3 := by linarith [le_self_pow₀ (by linarith : 1 ≤ v) (n := 3) (by decide)]
  have s2 := pow_pos sp 2
  have ss : s ^ 2 ≤ 1 / 4 := by nlinarith
  let B := ⌈(v ^ 3 / 4) / s ^ 2⌉₊
  have bl : v ^ 3 / 4 ≤ B * s ^ 2 := (div_le_iff₀ s2).mp (Nat.le_ceil _)
  have bu : B * s ^ 2 ≤ v ^ 3 / 2 := by
    have a := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
      (show 0 ≤ v ^ 3 / 4 / s ^ 2 by positivity)) s2
    rw [add_mul,div_mul_cancel₀ _ s2.ne'] at a
    change B * s ^ 2 < _ at a
    linarith
  have bk : (B : ℝ) ≤ v ^ 5 / 2 := by
    apply le_of_mul_le_mul_right _ s2
    linarith only [bu,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one sv 2)
      (show 0 ≤ v ^ 3 by positivity)]
  have dp : 0 < 1 - f.C := lt_of_lt_of_le (by positivity) dl
  have hu : 1 ≤ (1 - f.C) * (8 * v ^ 3 / s) := by
    rw [← mul_div_assoc,le_div_iff₀ sp]
    linarith only [mul_le_mul_of_nonneg_right dl (show 0 ≤ v ^ 3 by positivity),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one sv 3) sp.le]
  obtain ⟨H,n,h,eq,hl,hh,hi,gap⟩ := rounded_height (mul_pos f.ht f.Cp).le
    (show f.t * f.C ≤ 1 / 2 by linarith [mul_le_of_le_one_right f.ht.le f.Cle, f.small])
    dp (du.trans ss) hu
  have height : h * f.D = n + f.t := by
    have e : h = (n + f.t) * f.C := by linarith only [eq]
    rw [e,mul_assoc,f.CD,mul_one]
  have hs : (H : ℝ) * s ≤ 16 * v ^ 3 := by
    rw [← mul_div_assoc] at hi
    linarith only [(le_div_iff₀ sp).mp hi]
  refine ⟨B,H,n,h,height,bl,bu,?_,bk,?_,hh,hs,?_,gap.le.trans du⟩
  · linarith [mul_le_mul_of_nonneg_left ss (Nat.cast_nonneg (α := ℝ) B)]
  · linarith only [(div_le_iff₀ sp).mp ((div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mp hl)]
  · linarith only [mul_le_mul_of_nonneg_right hs vp.le,
      mul_le_mul_of_nonneg_left sv (Nat.cast_nonneg (α := ℝ) H)]

/-- The end cost has two terms. The first uses 1 ≤ (vs)³ and the second
uses the chosen height. In particular the height need not be of order m². -/
private theorem end_cost (f : Frame) {s v h : ℝ} (sp : 0 < s) (sv : 1 ≤ v * s)
    (ms : f.m * s ^ 2 ≤ 4) (ps : f.p ≤ 2 * s)
    (hp : 0 ≤ h) (hs : h * s ≤ 16 * v ^ 3) :
    11 * (f.m : ℝ) ^ 2 * f.p + 50 * h * f.p ≤ 1952 * v ^ 3 := by
  have m2 : (f.m : ℝ) ^ 2 * s ≤ 16 * v ^ 3 := by
    apply le_of_mul_le_mul_right _ (pow_pos sp 3)
    linarith only [pow_le_pow_left₀ (by positivity) ms 2, pow_le_pow_left₀ zero_le_one sv 3]
  linarith only [hs,m2,mul_le_mul_of_nonneg_left ps hp,
    mul_le_mul_of_nonneg_left ps (sq_nonneg (f.m : ℝ))]

/-- A single band with its own staircase ends. Reflecting the whole band
lets the target tilt have positive sign. -/
theorem directed_tail_band {v s : ℝ} (hv : 4000000 ≤ v) (sp : 0 < s)
    (su : s ≤ 1 / 2000) (sv : 1 ≤ v * s) :
    ∃ (B H : ℕ), (B : ℝ) ≤ v ^ 5 / 2 ∧ (H : ℝ) ≤ v ^ 5 / 2 ∧
      Supplies {0, s ^ 2, -Real.arccos (1 - Real.tan (s ^ 2))} (box B H)
        (B * (H : ℝ) - 4000 * v ^ 3)
        (atAngle (s ^ 2) (v ^ 6 / (6 * s ^ 3))) := by
  obtain ⟨f,beta,tu,dl,du,ms,ps,gamma⟩ := small_frame sp su
  obtain ⟨B,H,n,h,height,bl,bu,big,bk,hl,hh,hs,hk,gap⟩ :=
    patch_dimensions hv sp su sv f dl du
  have vp : 0 < v := by linarith
  have R : 100 ≤ v ^ 3 := by
    linarith [le_self_pow₀ (by linarith : 1 ≤ v) (n := 3) (by decide)]
  have bp := Nat.cast_nonneg (α := ℝ) B
  have hbig : v ^ 3 ≤ h := by
    have hp : 0 ≤ h := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ h * s) sp
    linarith [mul_le_mul_of_nonneg_left su hp]
  have hp : 0 ≤ h := by linarith
  have hsu := (mul_le_mul_of_nonneg_right hh sp.le).trans hs
  have m : (f.m : ℝ) ≤ 4 * v ^ 2 := by
    apply le_of_mul_le_mul_right _ (pow_pos sp 2)
    linarith only [ms,pow_le_pow_left₀ zero_le_one sv 2]
  have mu : 100 * (f.m : ℝ) ≤ v ^ 3 := by
    linarith only [m,mul_le_mul_of_nonneg_right hv (sq_nonneg v),sq_nonneg v]
  have slope : f.t * h ≤ v ^ 3 / 4 := by
    linarith only [mul_le_mul_of_nonneg_right tu hp, mul_le_mul_of_nonneg_right hsu sp.le,
      mul_le_mul_of_nonneg_left su (show 0 ≤ v ^ 3 by positivity),R]
  have narrow : 2 * (f.w + 1) + f.t * h ≤ B / 2 := by
    linarith [f.whi, f.psmall]
  have mh : 2 * f.m ≤ h := by linarith
  have ends (W : ℝ) (hw : W ∈ Icc f.w (f.w + 1)) :
      Fits f.angles (f.trapezoid W h) (f.area W h - 1952 * v ^ 3) :=
    (f.end_fits hw mh).lower (by linarith only [end_cost f sp sv ms ps hp hsu])
  have band := f.band_with_counts (by simp [Frame.angles] : f.β ∈ f.angles)
    height (by linarith [f.wlo,f.mlarge,f.pp]) hp
    (by linarith : f.t * h + 2 * f.w ≤ B) ends
  have refl := band.reflect (A' := {0, s ^ 2, -f.γ}) (by
    intro x hx
    simp only [Frame.angles, mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp [beta])
  rw [beta,neg_neg] at refl
  have bt : B * f.t ≤ v ^ 3 := by linarith [mul_le_mul_of_nonneg_left tu bp]
  rw [← gamma]
  refine ⟨B,H,bk,?_,refl.mono ?_ ?_ (atAngle_mono _ ?_)⟩
  · linarith only [hk,mul_le_mul_of_nonneg_right hv (sq_nonneg (v ^ 2)),sq_nonneg (v ^ 2)]
  · rintro z ⟨a,b,c,d⟩; exact ⟨a,b,c,d.trans_le hh⟩
  · linarith only [bt,bu,mul_le_mul_of_nonneg_left gap bp,R]
  · have lower : v ^ 6 / (6 * s ^ 3) ≤ B * h / 4 := by
      rw [div_le_iff₀ (by positivity : 0 < 6 * s ^ 3)]
      linarith only [mul_le_mul bl hl (by positivity) (by positivity)]
    have bth : 4 * (B * f.t) ≤ B * h := by
      linarith only [bt, big, R, mul_le_mul_of_nonneg_left (R.trans hbig) bp]
    linarith only [lower,bth,mul_le_mul_of_nonneg_right narrow hp]

theorem small_tail_band {v s : ℝ} (hv : 4000000 ≤ v) (sp : 0 < s)
    (su : s ≤ 1 / 2000) (sv : 1 ≤ v * s) :
    ∃ (B H : ℕ) (α : ℝ), (B : ℝ) ≤ v ^ 5 / 2 ∧ (H : ℝ) ≤ v ^ 5 / 2 ∧
      Supplies {0, s ^ 2, α} (box B H) (B * (H : ℝ) - 4000 * v ^ 3)
        (atAngle (s ^ 2) (v ^ 6 / (6 * s ^ 3))) := by
  obtain ⟨B,H,h⟩ := directed_tail_band hv sp su sv
  exact ⟨B,H,_,h⟩

end SquarePacking.WastedSpace.Staircase
