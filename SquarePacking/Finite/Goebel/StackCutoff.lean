module

public import SquarePacking.Finite.Goebel.StackLayout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A necessary grid size for parallel stacks around a rectangular core

The two bands can have different heights, slack and independently chosen
shifts. Their common tilt can be chosen afresh at each grid size.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel.Bands

private theorem optimize {s c k D δ : ℝ} (dp : 0 < δ) (room : 64 * δ ≤ D) (dl : D ≤ 1)
    (kp : 0 ≤ k) (cp : 0 < c) (sp : 0 < s) (unit : c ^ 2 + s ^ 2 = 1) (small : s ≤ 4 * δ)
    (cost : (2 * c ^ 2 - c * s) * (1 + c) * (D - δ) - s / (2 * c) - (s ^ 2 + 2) * s ^ 2 ≤
      2 * k * (δ - s) * s ^ 2) :
    27 * (D - 2 * δ) ≤ 2 * k * δ ^ 3 := by
  have sl : s ≤ 1 / 16 := by linarith
  have cl : c ≤ 1 := by nlinarith
  have sq : s ^ 2 ≤ s / 16 := by nlinarith
  have cmin : 1 - s / 16 ≤ c := by nlinarith [mul_nonneg cp.le (sub_nonneg.mpr cl)]
  have prod : 4 - 5 * s / 2 ≤ (2 * c ^ 2 - c * s) * (1 + c) := by
    have L : 2 - 9 * s / 8 ≤ 2 * c ^ 2 - c * s := by nlinarith
    nlinarith only [mul_le_mul L (show 2 - s / 16 ≤ 1 + c by linarith)
      (by linarith) (by linarith), sp, sq_nonneg s]
  have frac : s / (2 * c) ≤ s := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have last : (s ^ 2 + 2) * s ^ 2 ≤ s / 4 := by
    linarith only [mul_le_mul_of_nonneg_right (show s ^ 2 + 2 ≤ 4 by linarith) (sq_nonneg s), sq]
  have budget : 4 * D - 4 * δ - 4 * s ≤ 2 * k * (δ - s) * s ^ 2 := by
    linarith only [cost, frac, last, sp, mul_le_mul_of_nonneg_right prod
      (show 0 ≤ D - δ by linarith), mul_le_mul_of_nonneg_left dl sp.le, mul_pos sp dp]
  have below : s < δ := by
    by_contra! no
    linarith only [budget, small, room, dp,
      mul_nonneg (mul_nonneg kp (sub_nonneg.mpr no)) (sq_nonneg s)]
  linarith only [budget, below, mul_nonneg (mul_nonneg kp (show 0 ≤ δ + 3 * s by positivity))
    (sq_nonneg (2 * δ - 3 * s))]

private theorem depth_needed {k a : ℕ} {W h c s D δ : ℝ}
    (B : StackBand W (k + h - a) c s)
    (dp : 0 < δ) (room : 64 * δ ≤ D) (dl : D ≤ 1 - 64 * δ) (ks : 1 ≤ (k : ℝ) * δ)
    (hlo : 1 - D - δ ≤ h) (hi : h ≤ 1 - D + δ) (cp : 0 < c) (sp : 0 < s)
    (unit : c ^ 2 + s ^ 2 = 1) (small : s ≤ 4 * δ)
    (width : (k : ℝ) / 2 ≤ W) (budget : B.loss ≤ 4 * k * δ)
    (nonneg : s * W + B.e * (W - B.q * s) ≤ B.loss) :
    (1 + c) * (D - δ) ≤ B.q * s ^ 2 ∧ (B.q : ℝ) / 2 ≤ B.loss := by
  have sl : s ≤ 1 / 16 := by linarith
  have cmin : 1 / 2 ≤ c := by nlinarith
  have cl : c ≤ 1 := by nlinarith
  have kp : 1 ≤ (k : ℝ) := by
    by_contra! lt
    nlinarith
  have bound : (B.q : ℝ) ≤ 4 * k := by
    linarith only [B.height, B.spare, sp, kp, hi, room, dp, Nat.cast_nonneg (α := ℝ) a,
      mul_le_mul_of_nonneg_left cmin (Nat.cast_nonneg (α := ℝ) B.q)]
  have sw : (k : ℝ) / 4 ≤ W - B.q * s := by
    linarith only [width, mul_le_mul bound sl sp.le (show (0 : ℝ) ≤ 4 * k by positivity)]
  have wp : 0 ≤ W := by linarith
  have spare : B.e ≤ 16 * δ := by
    apply le_of_mul_le_mul_left _ (show 0 < (k : ℝ) by linarith)
    linarith only [budget, nonneg, mul_nonneg sp.le wp, mul_le_mul_of_nonneg_left sw B.spare]
  have extra : k < B.q + a := by
    exact_mod_cast (show (k : ℝ) < B.q + (a : ℝ) by
      linarith only [B.height, small, spare, hlo, dl, dp,
        mul_le_of_le_one_right (Nat.cast_nonneg B.q) cl])
  have jump : (k : ℝ) + 1 ≤ (B.q : ℝ) + a := by exact_mod_cast extra
  have gap : D - δ ≤ B.q * (1 - c) := by linarith only [hi, B.height, jump, B.spare, sp]
  have lower : (1 + c) * (D - δ) ≤ B.q * s ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left gap (show 0 ≤ 1 + c by positivity),
      congrArg (fun v : ℝ => B.q * v) unit]
  have sq : D ≤ B.q * s ^ 2 := by
    linarith only [lower, room, dp, mul_le_mul_of_nonneg_right cmin (show 0 ≤ D - δ by linarith)]
  have prod : 1 ≤ B.q * (c * s) := by
    apply le_of_mul_le_mul_right _ sp
    linarith only [mul_le_mul_of_nonneg_right cmin (show 0 ≤ B.q * s ^ 2 by positivity),
      sq, small, room, dp]
  have frac : 1 / (4 * (c * s)) ≤ B.q / 4 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [prod])
  refine ⟨lower, ?_⟩
  linarith only [B.refined cp sp unit, frac, mul_nonneg sp.le wp,
    mul_nonneg B.spare (show 0 ≤ W - B.q * s by linarith),
    mul_le_mul_of_nonneg_left (show 3 / 4 ≤ c ^ 2 by nlinarith) (Nat.cast_nonneg (α := ℝ) B.q)]

/-- Necessary starting size for any two parallel-stack bands around a rectangular
integer core. The count gives each band its own shift, both endpoints included. -/
theorem stack_cutoff_lower {k a b : ℕ} {c s h y δ : ℝ}
    (A : StackBand (k + h) (k + h - b) c s) (B : StackBand b (k + h - a) c s)
    (cp : 0 < c) (sp : 0 < s) (sc : s ≤ c) (unit : c ^ 2 + s ^ 2 = 1)
    (dp : 0 < δ) (left : 64 * δ ≤ y) (right : 64 * δ ≤ 1 - y)
    (ks : 1 ≤ (k : ℝ) * δ) (hp : 0 ≤ h) (hi : h ≤ y + δ)
    (count : ((k : ℝ) ^ 2 + ⌊2 * y * k⌋₊) ≤ (a : ℝ) * b + A.capacity + B.capacity) :
    27 * ((1 - y) - 2 * δ) ≤ 2 * k * δ ^ 3 := by
  have kp : (0 : ℝ) < k := lt_of_not_ge fun bad =>
    (by linarith only [ks, mul_nonpos_of_nonpos_of_nonneg bad dp.le])
  have Lp : (0 : ℝ) ≤ k + h := by positivity
  have hl : h ≤ 1 := by linarith
  have sq : h ^ 2 ≤ 1 := by nlinarith
  have A0 := A.crude cp sp unit sc
  have B0 := B.crude cp sp unit sc
  have al : s * (k + h) ≤ A.loss := by
    linarith only [A0, mul_nonneg A.spare (show 0 ≤ k + h - A.q * s by linarith [A.wide])]
  have bl : 0 ≤ B.loss := by
    linarith only [B0, mul_nonneg sp.le (Nat.cast_nonneg b),
      mul_nonneg B.spare (show 0 ≤ b - B.q * s by linarith [B.wide])]
  have an : 0 ≤ A.loss := (mul_nonneg sp.le Lp).trans al
  have area : A.loss + B.loss ≤ 2 * k * (h - y) + 2 := by
    unfold StackBand.loss
    linarith only [count, sq, Nat.lt_floor_add_one (2 * y * k)]
  have hlo : 1 - (1 - y) - δ ≤ h := by
    apply le_of_mul_le_mul_left _ kp
    linarith only [area, bl, an, ks]
  have budget : A.loss + B.loss ≤ 2 * k * δ + 2 := by
    linarith only [area, mul_le_mul_of_nonneg_left hi kp.le]
  have small : s ≤ 4 * δ := by
    apply le_of_mul_le_mul_left _ kp
    linarith only [budget, ks, bl, al, mul_nonneg sp.le hp]
  have hi' : h ≤ 1 - (1 - y) + δ := by linarith
  have dl : 1 - y ≤ 1 - 64 * δ := by linarith
  obtain ⟨qA, bound⟩ := depth_needed A dp right dl ks hlo hi' cp sp unit small
    (by linarith) (by linarith) A0
  have wide : (k : ℝ) / 2 ≤ b := by
    have qa : (A.q : ℝ) ≤ 8 * k * δ := by linarith only [budget, bound, ks, bl]
    have sa : A.e ≤ 16 * δ := by
      have rem : (k : ℝ) / 4 ≤ k + h - A.q * s := by
        have qs : (A.q : ℝ) ≤ (k : ℝ) / 4 := by
          linarith only [qa, mul_le_mul_of_nonneg_left (show δ ≤ 1 / 32 by linarith) kp.le]
        linarith only [qs, hp, kp, mul_le_of_le_one_right (Nat.cast_nonneg A.q)
          (show s ≤ 1 by linarith)]
      apply le_of_mul_le_mul_left _ kp
      linarith only [A0, budget, bl, ks, mul_le_mul_of_nonneg_left rem A.spare, mul_nonneg sp.le Lp]
    have kl : 1 ≤ (k : ℝ) := by nlinarith
    linarith only [sa, small, A.height, qa, hp, kl, left, right, dp,
      mul_le_of_le_one_right (Nat.cast_nonneg A.q) (show c ≤ 1 by nlinarith),
      mul_le_mul_of_nonneg_left (show δ ≤ 1 / 64 by linarith) kp.le]
  obtain ⟨qB, _⟩ := depth_needed B dp right dl ks hlo hi' cp sp unit small wide (by linarith) B0
  have loss : 2 * k * s - s ^ 2 + (c ^ 2 - c * s) * A.q + c ^ 2 * B.q - 2 * (1 / (4 * (c * s))) ≤
      2 * k * δ + 2 := by
    linarith only [A.refined cp sp unit, B.refined cp sp unit, budget,
      congrArg (fun v => s * v) A.height, mul_nonneg hp sp.le,
      mul_nonneg A.spare (show 0 ≤ k + h - A.q * s - s by linarith [A.wide]),
      mul_nonneg B.spare (show 0 ≤ b - B.q * s by linarith [B.wide])]
  apply optimize dp right (by linarith) kp.le cp sp unit small
  have div : 2 * (1 / (4 * (c * s))) * s ^ 2 = s / (2 * c) := by field_simp; ring
  linarith only [div, mul_le_mul_of_nonneg_right loss (sq_nonneg s),
    mul_le_mul_of_nonneg_left qA (show 0 ≤ c ^ 2 - c * s by nlinarith),
    mul_le_mul_of_nonneg_left qB (sq_nonneg c)]

end SquarePacking.Goebel.Bands
