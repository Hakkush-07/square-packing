module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ReturnTraces
import Mathlib.Tactic.Linarith

/-! # Checking a return window by a margin in physical coordinates -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

variable {v : Point → ℝ} {s a b l r m γ : ℝ}

def returnBox (a b l r m : ℝ) : Set Point := Icc (a - m) (b + m) ×ˢ Icc l r

/-- An interior margin works for every admissible starting height, so
the covering can be fixed before choosing the middle sections. -/
theorem return_margin (F : TransverseFlow v s)
    (speed : ∀ p, |v p| ≤ 4 * |γ|) (anchor : s ∈ Icc l r)
    (room : 4 * |γ| * (r - l) ≤ m) (wide : a + 2 * m + 3 ≤ b) :
    a ≤ b ∧ (∀ t ∈ Icc l r, F.position t a + 3 ≤ F.position t b) ∧
      sweptRegion F a b l r ⊆ returnBox a b l r m ∧
      ∀ x ∈ Icc (a + m) (b - m), ∀ t ∈ Icc l r, F.label (x,t) ∈ Icc a b := by
  have nm := (mul_nonneg (show 0 ≤ 4 * |γ| by positivity)
    (sub_nonneg.mpr (anchor.1.trans anchor.2))).trans room
  have shift (t) (ht : t ∈ Icc l r) (y) : |F.position t y - y| ≤ m := by
    let K : NNReal := ⟨4 * |γ|,by positivity⟩
    have vel (z) : ‖v z‖ ≤ K := (Real.norm_eq_abs _).trans_le (speed z)
    have h := (F.lipschitz_trajectory (L := K) vel y).dist_le_mul t s
    rw [Real.dist_eq,F.initial,Real.dist_eq] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (abs_le.mpr
      ⟨by linarith [ht.1,anchor.2],by linarith [ht.2,anchor.1]⟩ : |t - s| ≤ r - l)
      K.coe_nonneg).trans room)
  refine ⟨by linarith,?_,?_,?_⟩
  · intro t ht
    linarith [(abs_le.mp (shift t ht a)).2,(abs_le.mp (shift t ht b)).1]
  · intro z hz
    have left := (abs_le.mp (shift _ hz.1 a)).1
    have right := (abs_le.mp (shift _ hz.1 b)).2
    exact ⟨⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩,hz.1⟩
  intro x hx t ht
  have stay := shift t ht (F.label (x,t))
  rw [show F.position t (F.label (x,t)) = x from F.position_label (x,t)] at stay
  exact ⟨by linarith [hx.1,(abs_le.mp stay).2],by linarith [hx.2,(abs_le.mp stay).1]⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
