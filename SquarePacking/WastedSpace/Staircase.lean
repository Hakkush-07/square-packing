module

public import SquarePacking.WastedSpace.Staircase.Height
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Staircase packings with two and three orientations

The two tilted bands reuse their angles. The two-angle construction fills the
ends with upright cells. The three-angle construction repeats a two-layer
block in each end. See `Staircase.Bands` for the geometry and `Staircase.Height`
for the solutions of the stack equation.

Parameterize the side by a cube or a fifth power. The estimates are uniform
in the fractional part, since the core absorbs the integer rounding.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.Staircase

/-- Both fillings are available for the same height. All the coarse upper
bounds are stated in the auxiliary scale x, the square root of the target height. -/
private theorem common {L x : ℝ} (hx : 4000000 ≤ x) (hL : 4 * x ^ 2 ≤ L) :
    ∃ (f : Frame) (k n : ℕ) (h : ℝ), L = k + h ∧ h * f.D = n + f.t ∧
      2 * f.m ≤ h ∧ f.t * h + 2 * f.w ≤ k ∧ h ≤ 2 * x ^ 2 ∧ f.t * x ≤ 4 ∧
      (f.m : ℝ) ≤ 2*x ∧ f.p ^ 2 * x ≤ 8 ∧ x ^ 2 ≤ h ∧ 1 ≤ f.t * x ∧
      f.β = -Real.arctan f.t ∧ f.γ = Real.arccos (1 - f.t) ∧ 5 / 4 ≤ f.t * x := by
  have wide : x ^ 2 ≤ L := by linarith [sq_nonneg x]
  obtain ⟨k,h,split,lo,hi⟩ := core_exists wide
  obtain ⟨f,n,height,strong,th,β,γ⟩ := exists_frame_strong hx lo hi
  have tl : 1 ≤ f.t * x := by linarith
  have mx : (f.m : ℝ) ≤ 2*x := by
    apply le_of_mul_le_mul_left _ f.ht
    linarith [f.mhi,f.psmall]
  have mh : 2 * f.m ≤ h := by nlinarith
  have hh : h ≤ 2 * x ^ 2 := by nlinarith
  have hk : h ≤ k := by linarith
  have fw : f.w ≤ (f.m : ℝ) := by linarith [f.whi,f.psmall]
  have kh : f.t * h + 2 * f.w ≤ k := by
    have h0 := (sq_nonneg x).trans lo
    have m : 8 * x ≤ x ^ 2 := by nlinarith
    linarith only [hk,mx,lo,m,fw,mul_le_mul_of_nonneg_right f.small h0,h0]
  refine ⟨f,k,n,h,split,height,mh,kh,hh,th,mx,?_,lo,tl,β,γ,strong⟩
  have bound : f.p ^ 2 ≤ 2 * f.t := by linarith [f.psq, sq_nonneg f.t]
  linarith [mul_le_mul_of_nonneg_right bound (show 0 ≤ x by linarith)]

theorem two_cubic {v : ℝ} (hv : 4000000 ≤ v) :
    ∃ β : ℝ, Fits {0, β} (box (v ^ 3) (v ^ 3)) ((v ^ 3) ^ 2 - 36 * v ^ 2) := by
  have wide : 4 * v ^ 2 ≤ v ^ 3 := by
    linarith [mul_le_mul_of_nonneg_right hv (sq_nonneg v), sq_nonneg v]
  obtain ⟨f,k,n,h,split,height,mh,kh,hh,th,_,_⟩ := common hv wide
  have hp : 0 ≤ h := by linarith [f.mlarge]
  have wp : 0 ≤ f.w := by linarith [f.mlarge,f.wlo,f.pp]
  refine ⟨f.β, (f.two_fits height split hp (by linarith)).lower ?_⟩
  linarith only [hh, mul_le_mul_of_nonneg_right th (sq_nonneg v),
    show 1 ≤ v ^ 2 by nlinarith]

/-- The core dimensions, angles and cost of the outer bands, independently
of how we fill the core. -/
theorem quintic_frame_strong {v : ℝ} (hv : 2000 ≤ v) :
    ∃ (f : Frame) (k n : ℕ) (h : ℝ), v ^ 5 = k + h ∧ h * f.D = n + f.t ∧
      2 * f.m ≤ h ∧ f.t * h + 2 * f.w ≤ k ∧ v ^ 4 ≤ h ∧ h ≤ 2 * v ^ 4 ∧
      1 ≤ f.t * v ^ 2 ∧ f.t * v ^ 2 ≤ 4 ∧ (f.m : ℝ) ≤ 2 * v ^ 2 ∧ f.p * v ≤ 3 ∧
      f.β = -Real.arctan f.t ∧ f.γ = Real.arccos (1 - f.t) ∧
      2 * v ^ 5 * f.t + 4 * (11 * f.m ^ 2 * f.p + 50 * h * f.p) ≤ 1800 * v ^ 3 ∧
      1 ≤ -f.β * v ^ 2 := by
  have vp : 0 < v := by linarith
  have big : 4000000 ≤ v ^ 2 := by nlinarith
  have wide : 4 * (v ^ 2) ^ 2 ≤ v ^ 5 := by
    linarith [mul_le_mul_of_nonneg_right hv (sq_nonneg (v ^ 2)), sq_nonneg (v ^ 2)]
  obtain ⟨f,k,n,h,split,height,mh,kh,hh,th,mx,px,lo,tl,beta,gamma,strong⟩ := common big wide
  have pv : f.p * v ≤ 3 := by
    have e : (f.p * v) ^ 2 ≤ 8 := by rw [mul_pow]; exact px
    nlinarith
  have pp := mul_le_mul_of_nonneg_right pv (show 0 ≤ v ^ 3 by positivity)
  have mp := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg f.m) mx 2) f.pnn
  have hp := mul_le_mul_of_nonneg_right hh f.pnn
  refine ⟨f,k,n,h,split,height,mh,kh,by linarith only [lo],by linarith only [hh],
    tl,th,mx,pv,beta,gamma,?_,?_⟩
  · linarith only [mp, hp, pp, mul_le_mul_of_nonneg_right th
      (show 0 ≤ v ^ 3 by positivity), show 0 < v ^ 3 by positivity]
  · have c : 4 / 5 ≤ f.C := by
      nlinarith [f.CD, f.Dhi, f.small, f.ht, f.Cp]
    have hβ : 0 ≤ -f.β := by rw [beta, neg_neg]; exact Real.arctan_nonneg.mpr f.ht.le
    have a := Real.sin_le hβ
    rw [Real.sin_neg, f.sin_eq] at a
    change -(-f.t * f.C) ≤ -f.β at a
    have lb : 4 / 5 * f.t ≤ -f.β := by linarith [mul_le_mul_of_nonneg_left c f.ht.le]
    linarith only [strong, mul_le_mul_of_nonneg_right lb (sq_nonneg v)]

/-- The same frame without the exact threshold condition. -/
theorem quintic_frame {v : ℝ} (hv : 2000 ≤ v) :
    ∃ (f : Frame) (k n : ℕ) (h : ℝ), v ^ 5 = k + h ∧ h * f.D = n + f.t ∧
      2 * f.m ≤ h ∧ f.t * h + 2 * f.w ≤ k ∧ v ^ 4 ≤ h ∧ h ≤ 2 * v ^ 4 ∧
      1 ≤ f.t * v ^ 2 ∧ f.t * v ^ 2 ≤ 4 ∧ (f.m : ℝ) ≤ 2 * v ^ 2 ∧ f.p * v ≤ 3 ∧
      f.β = -Real.arctan f.t ∧ f.γ = Real.arccos (1 - f.t) ∧
      2 * v ^ 5 * f.t + 4 * (11 * f.m ^ 2 * f.p + 50 * h * f.p) ≤ 1800 * v ^ 3 := by
  obtain ⟨f,k,n,h,a,b,c,d,e,g,i,j,l,m,p,q,z,_⟩ := quintic_frame_strong hv
  exact ⟨f,k,n,h,a,b,c,d,e,g,i,j,l,m,p,q,z⟩

theorem three_quintic {v : ℝ} (hv : 2000 ≤ v) :
    ∃ β γ : ℝ, Fits {0, β, γ} (box (v ^ 5) (v ^ 5)) ((v ^ 5) ^ 2 - 1800 * v ^ 3) := by
  obtain ⟨f,k,n,h,split,height,mh,kh,_,_,_,_,_,_,_,_,cost⟩ := quintic_frame hv
  exact ⟨f.β, f.γ, (f.three_fits height split mh kh).lower (by linarith only [cost])⟩

end SquarePacking.WastedSpace.Staircase
