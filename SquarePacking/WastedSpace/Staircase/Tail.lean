module

public import SquarePacking.WastedSpace.Staircase.Populations
public import SquarePacking.WastedSpace.Staircase.RotatedGrid
public import SquarePacking.WastedSpace.Staircase.TailBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Attaining the upper tail with at most two new orientations

The same outer bands work for every target. When the selected target is
the positive staircase tilt itself, only one new orientation is needed.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.Staircase

private theorem tail_patch {v s : ℝ} (hv : 4000000 ≤ v)
    (sp : 0 < s) (sv : 1 ≤ v * s) :
    ∃ (B H : ℕ) (α : ℝ), (B : ℝ) ≤ v ^ 5 / 2 ∧ (H : ℝ) ≤ v ^ 5 / 2 ∧
      Supplies {0, s ^ 2, α} (box B H) (B * (H : ℝ) - 4000 * v ^ 3)
        (atAngle (s ^ 2) (v ^ 6 / (16000000000 * s ^ 3))) := by
  have vp : 0 < v := by linarith
  by_cases small : s ≤ 1 / 2000
  · obtain ⟨B,H,α,bk,hk,patch⟩ := small_tail_band hv sp small sv
    refine ⟨B,H,α,bk,hk,patch.lower le_rfl (atAngle_mono _ ?_)⟩
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  let B := ⌈v ^ 3⌉₊
  have bl : v ^ 3 ≤ B := Nat.le_ceil _
  have bu : (B : ℝ) < v ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have R : 100 ≤ v ^ 3 := by
    linarith [le_self_pow₀ (by linarith : 1 ≤ v) (n := 3) (by decide)]
  have bk : (B : ℝ) ≤ v ^ 5 / 2 := by
    linarith only [bu,R,mul_le_mul_of_nonneg_right (show 10 ≤ v ^ 2 by nlinarith)
      (show 0 ≤ v ^ 3 by positivity)]
  have grid := (rotated_grid (s ^ 2) (by linarith : (4 : ℝ) ≤ B)).single
    (by simp : s ^ 2 ∈ ({0,s ^ 2,0} : Set ℝ))
  refine ⟨B,B,0,bk,bk,grid.lower (by linarith) (atAngle_mono _ ?_)⟩
  have a : 2 ≤ 16000000000 * s ^ 3 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2000) (not_le.mp small).le 3]
  apply le_trans (b := v ^ 6 / 2)
  · exact div_le_div_of_nonneg_left (by positivity) (by norm_num) a
  · linarith only [pow_le_pow_left₀ (by positivity) bl 2,
      mul_le_mul_of_nonneg_left (R.trans bl) (Nat.cast_nonneg (α := ℝ) B),
      Nat.cast_nonneg (α := ℝ) B]

private theorem allow {A A' : Set ℝ} {U : Set Point} {b : ℝ} {p : ℝ → ℝ}
    (s : Supplies A U b p) (sub : A ⊆ A') : Supplies A' U b p := by
  obtain ⟨n,f,hn,ha,hu,hd,hc⟩ := s
  exact ⟨n,f,hn,fun i => sub (ha i),hu,hd,hc⟩

/-- For each target s², a possibly different packing. The angle γ depends
only on the side, so it can itself be chosen as the target. -/
theorem quintic_tail {v : ℝ} (hv : 4000000 ≤ v) :
    ∃ β γ : ℝ, γ * v ∈ Icc (1 : ℝ) 6 ∧ ∀ s : ℝ, 0 < s → 1 ≤ v * s →
      ∃ (n : ℕ) (P : Packing (Fin n) (v ^ 5) (v ^ 5)) (α : ℝ),
        P.waste ≤ 5800 * v ^ 3 ∧
        (∀ i, (P.tile i).angle ∈ ({0, β, γ, s ^ 2, α} : Set ℝ)) ∧
        v ^ 6 / (16000000000 * s ^ 3) ≤
          ∑ i, if (P.tile i).angle = s ^ 2 then (1 : ℝ) else 0 := by
  have vp : 0 < v := by linarith
  obtain ⟨f,k,n,h,split,height,mh,kh,hl,hh,tl,th,_,pv,beta,gamma,cost⟩ :=
    quintic_frame (by linarith : 2000 ≤ v)
  obtain ⟨bs,gs⟩ := tilt_sizes f vp tl th pv beta gamma
  have bn : f.β < 0 := by
    have pos := pos_of_mul_pos_left (by linarith [bs.1] : 0 < -f.β * v ^ 2) (sq_nonneg v)
    linarith
  refine ⟨f.β,f.γ,gs,?_⟩
  intro s sp sv
  obtain ⟨B,H,α,bk,hk,patch⟩ := tail_patch hv sp sv
  have wide : v ^ 5 / 2 ≤ k := by
    linarith only [split,hh,mul_le_mul_of_nonneg_right hv (sq_nonneg (v ^ 2)),sq_nonneg (v ^ 2)]
  let A : Set ℝ := {0, f.β, f.γ, s ^ 2, α}
  have sub : f.angles ⊆ A := by
    simp only [Frame.angles,A,Set.insert_subset_iff,Set.singleton_subset_iff]; simp
  have sub' : ({0, s ^ 2, α} : Set ℝ) ⊆ A := by
    simp only [A,Set.insert_subset_iff,Set.singleton_subset_iff]; simp
  have core := (allow patch sub').in_grid (sub f.zero_mem)
    (by exact_mod_cast bk.trans wide : B ≤ k) (by exact_mod_cast hk.trans wide : H ≤ k)
  let cost₀ := 11 * (f.m : ℝ) ^ 2 * f.p + 50 * h * f.p
  have ends (W : ℝ) (hW : W ∈ Icc f.w (f.w + 1)) :
      Fits A (f.trapezoid W h) (f.area W h - cost₀) :=
    allow ((f.end_fits hW mh).lower (by unfold cost₀; linarith)) sub
  have full := f.square_with_counts (by simp [A]) core height split
    (by linarith [f.wlo,f.mlarge,f.pp]) ((show 0 ≤ v ^ 4 by positivity).trans hl) kh ends
  obtain ⟨N,P,num,ang,cnt⟩ := full.toPacking
  refine ⟨N,P,α,?_,ang,?_⟩
  · rw [Packing.waste,Fintype.card_fin]
    unfold cost₀ at num
    linarith only [num,cost]
  · have a := cnt (s ^ 2)
    simpa [atAngle,sp.ne',(bn.trans (pow_pos sp 2)).ne'] using a

end SquarePacking.WastedSpace.Staircase
