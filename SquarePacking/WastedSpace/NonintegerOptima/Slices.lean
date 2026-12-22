module

public import SquarePacking.WastedSpace.NonintegerOptima.Rectangle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Filling the ends by horizontal slices -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.NonintegerOptima

open Staircase Set

/-- The slices share one auxiliary angle. Each triangle costs at most
7q²/2 and its adjoining rectangle costs at most 27q². -/
private theorem stack_slices {A : Set ℝ} (zero : 0 ∈ A) (f : Frame) {q : ℝ}
    (qp : 0 < q) (slope : f.t * q ^ 4 ≤ 7)
    (rect : ∀ B : ℝ, 4 * q ^ 2 ≤ B → Fits A (box B (q ^ 3)) (B * q ^ 3 - 27 * q ^ 2))
    (P : ℕ) {W : ℝ} (lo : 4 * q ^ 2 ≤ W) :
    Fits A (f.trapezoid W (P * q ^ 3)) (f.area W (P * q ^ 3) - 31 * P * q ^ 2) := by
  induction P generalizing W with
  | zero =>
    apply (Fits.grid zero 0 0).mono
    · rintro z ⟨a, b, _⟩
      simp at b
      linarith
    · simp [Frame.area]
  | succ P ih =>
    let h := ((P + 1 : ℕ) : ℝ) * q ^ 3
    have eq : h = q ^ 3 + P * q ^ 3 := by unfold h; push_cast; ring
    let bot := {z | z ∈ f.trapezoid W h ∧ z.2 < q ^ 3}
    let top := {z | z ∈ f.trapezoid W h ∧ q ^ 3 < z.2}
    have sub : box W (q ^ 3) ⊆ bot := by
      rintro z ⟨a, b, c, d⟩
      exact ⟨⟨a, by unfold Frame.X; linarith [mul_pos f.ht c], c,
        by linarith [show 0 ≤ (P : ℝ) * q ^ 3 by positivity]⟩, d⟩
    have tr : ∀ z ∈ f.trapezoid (W + f.t * q ^ 3) (P * q ^ 3), (0 + z.1, q ^ 3 + z.2) ∈ top := by
      rintro z ⟨a, b, c, d⟩
      unfold Frame.X at b
      exact ⟨⟨by simpa, by unfold Frame.X; linarith, by positivity, by linarith⟩, by linarith⟩
    have g := ih (W := W + f.t * q ^ 3) (le_add_of_le_of_nonneg lo (mul_pos f.ht
      (pow_pos qp 3)).le)
    apply (((rect _ lo).mono sub le_rfl).add (T := f.trapezoid W h) (g.move 0 (q ^ 3) tr)
      (fun _ hz => hz.1) (fun _ hz => hz.1) (fun _ a b => (not_lt.mpr a.2.le) b.2)).lower
    unfold Frame.area
    push_cast
    linarith only [mul_le_mul_of_nonneg_right slope (sq_nonneg q), sq_nonneg q]

/-- The last strip has height at most two. -/
theorem ends {q : ℕ} (hq : 2000000 ≤ (q : ℝ)) (f : Frame) (slope : f.t * (q : ℝ) ^ 4 ≤ 7)
    {P : ℕ} {h : ℝ} (base : (q : ℝ) ^ 4 ≤ h)
    (lo : P * (q : ℝ) ^ 3 ≤ h) (hi : h ≤ P * (q : ℝ) ^ 3 + 2) :
    ∃ γ : ℝ, ∀ W ∈ Icc (4 * (q : ℝ) ^ 2) (4 * (q : ℝ) ^ 2 + 1),
      Fits {0, f.β, γ} (f.trapezoid W h) (f.area W h - 34 * h / q) := by
  have qp : 0 < (q : ℝ) := by linarith
  obtain ⟨γ, rect⟩ := rectangles hq
  refine ⟨γ, ?_⟩
  rintro W ⟨wl, wu⟩
  let x : ℝ := q
  change 2000000 ≤ x at hq
  have x1 : 1 ≤ x := by linarith
  have x3 : 100 ≤ x ^ 3 := by linarith [le_self_pow₀ x1 (by decide : 3 ≠ 0)]
  have step : f.t * x ≤ 1 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < x ^ 3)
    change f.t * x ^ 4 ≤ 7 at slope
    linarith
  have cap : (4 * x ^ 2 + 1) * x ≤ h / 2 := by
    change x ^ 4 ≤ h at base
    linarith only [mul_le_mul_of_nonneg_right (show 10 ≤ x by linarith)
      (pow_nonneg (zero_le_one.trans x1) 3), le_self_pow₀ x1 (by decide : 3 ≠ 0), base]
  have endcost : 2 * (W + f.t * h) * x ≤ 3 * h := by
    have hp : 0 ≤ h := le_trans (by positivity) base
    change W ≤ 4 * x ^ 2 + 1 at wu
    linarith only [mul_le_mul_of_nonneg_right step hp, cap,
      mul_le_mul_of_nonneg_right wu (show 0 ≤ x by positivity)]
  have fit := stack_slices (A := {0, f.β, γ}) (by simp) f qp slope
    (rect (by simp) (by simp)) P wl
  apply fit.mono
  · exact fun z hz => ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.trans_le lo⟩
  have tail : f.area W h - f.area W (P * (q : ℝ) ^ 3) ≤ 2 * (W + f.t * h) := by
    unfold Frame.area
    linarith only [mul_le_mul_of_nonneg_left hi (show 0 ≤ W from le_trans (by positivity) wl),
      mul_le_mul_of_nonneg_left hi (mul_nonneg f.ht.le (le_trans (by positivity) base)),
      mul_nonneg f.ht.le (sq_nonneg (h - P * (q : ℝ) ^ 3))]
  apply le_of_mul_le_mul_right _ qp
  rw [sub_mul, div_mul_cancel₀ _ qp.ne']
  change 2 * (W + f.t * h) * (q : ℝ) ≤ 3 * h at endcost
  linarith only [mul_le_mul_of_nonneg_right tail qp.le, endcost, lo]

end SquarePacking.WastedSpace.NonintegerOptima
