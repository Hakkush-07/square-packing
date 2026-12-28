module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Retained
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform choices for the retained grid

Set L = x³⁰. Allow the cap to range from x⁻² to x⁻¹ and the grid
width to grow as slowly as needed up to x². The cost multiplier D
is chosen before the stage tolerance h.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging Filter

variable {K J A ρ ξ D h γ δ₀ : ℝ}

def launchPrice (K J A ρ γ : ℝ) :=
  max 2 (max (3 / γ) (max K (max J (max A (rowError K ρ)))))

theorem large_launch (pg : 0 < γ) (sg : γ ≤ 1 / 10) (nf : 0 ≤ ξ)
    (price : launchPrice K J A ρ γ ≤ D) (ph : 0 < h) (pd : 0 < δ₀) :
    ∃ X Y : ℝ, 1 ≤ X ∧ 0 < Y ∧ ∀ x ≥ X, ∀ W ≥ Y, ∀ δ : ℝ,
      1 / x ^ 2 ≤ δ → δ ≤ 1 / x →
      0 < δ ∧ δ ≤ δ₀ ∧ δ ≤ slopeCutoffAngle ∧ 1 / x ^ 4 ≤ δ / 2 ∧
      Launch K J A ρ ξ D h γ (1 / x ^ 3) W δ := by
  simp only [launchPrice,max_le_iff] at price
  obtain ⟨p,cost,c,j,a,run⟩ := price
  let y := max (10 / γ) (3 / (h * γ))
  refine ⟨max 2 (max (1 / h) (max (1 / δ₀) (1 / slopeCutoffAngle))),y,
    le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_max_left ..),by unfold y; positivity,?_⟩
  intro x hx W hw δ lo hi
  obtain ⟨two,ht,hd,hc⟩ := (by simpa only [max_le_iff] using hx :
    2 ≤ x ∧ 1 / h ≤ x ∧ 1 / δ₀ ≤ x ∧ 1 / slopeCutoffAngle ≤ x)
  have px : 0 < x := by linarith
  have inv {z : ℝ} (pz : 0 < z) (hz : 1 / z ≤ x) : 1 / x ≤ z :=
    (div_le_iff₀ px).mpr (by rw [mul_comm]; exact (div_le_iff₀ pz).mp hz)
  obtain ⟨wide,slow⟩ := max_le_iff.mp hw
  have v := (div_le_iff₀ pg).mp wide
  have w := (div_le_iff₀ (mul_pos ph pg)).mp slow
  have pw := (show 0 < 10 / γ by positivity).trans_le wide
  refine ⟨lt_of_lt_of_le (by positivity) lo,hi.trans (inv pd hd),
    hi.trans (inv slopeCutoffAngle_pos hc),?_,pg,sg,pw,by linarith,by linarith,?_,p,cost,c,
    j,a,run,ph,hi.trans (inv ph ht),?_,nf⟩
  · apply le_trans _ (div_le_div_of_nonneg_right lo (by norm_num : (0 : ℝ) ≤ 2))
    field_simp
    nlinarith
  · apply le_trans (div_le_self zero_le_one
      (one_le_pow₀ (show 1 ≤ x by linarith) : 1 ≤ x ^ 3))
    linarith
  · apply le_trans _ (mul_le_mul_of_nonneg_left lo ph.le)
    have k := (div_le_iff₀ ph).mp ht
    field_simp
    linarith

end SquarePacking.WastedSpace.SharpWaste.Spans
