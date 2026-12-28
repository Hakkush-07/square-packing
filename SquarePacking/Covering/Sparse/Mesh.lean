module

public import SquarePacking.Covering.Circle
import Mathlib.Tactic.Ring

/-! # Short steps on a sparse set of tilts

Group the equal steps in each digit. Each group can reuse one window,
so replacing its mean by point values costs at most twice the width
times the mass, regardless of the number of repetitions.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.Covering.Sparse

variable {F : ℝ → ℝ} {m E s u : ℝ} {D : ℕ}

/-- A whole block of equal steps loses one width in displacement.
The statement includes a zero-length block. -/
theorem block (P : PhaseBounds F m) (step : WindowStep F E s)
    (hu : 0 < u) (low : u ≤ s) (high : s ≤ 2 * u) (he : 0 ≤ E) (q : ℕ) (X : ℝ) :
    F (X + q * s - 4 * u ^ 2) ≤ F X + 8 * m * u ^ 2 + q * (E / u) := by
  obtain ⟨b, hb, hbs, jump⟩ := step
  have width : b ≤ 4 * u ^ 2 := by nlinarith
  let Y := X - 4 * u ^ 2 + q * s
  have left : windowMean F b (X - 4 * u ^ 2) ≤ F X + m * (4 * u ^ 2) := by
    apply P.mean_le hb
    intro z hz
    exact (P.drop z X (by linarith [hz.2])).trans (by
      gcongr
      · exact P.mass
      · linarith [hz.1])
  have right : F Y - m * (4 * u ^ 2) ≤ windowMean F b Y := by
    apply P.le_mean hb
    intro z hz
    have le := mul_le_mul_of_nonneg_left (show z - Y ≤ 4 * u ^ 2 by linarith [hz.2]) P.mass
    linarith only [P.drop Y z hz.1, le]
  have iter : windowMean F b Y ≤ windowMean F b (X - 4 * u ^ 2) + q * (E / s) :=
    Phase.iterate jump _ q
  rw [show X + q * s - 4 * u ^ 2 = Y by unfold Y; ring]
  linarith only [left, right, iter, mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left he hu low) (Nat.cast_nonneg (α := ℝ) q)]

/-- Of D steps take q short ones. This subtracts q copies of the digit
spacing from the displacement obtained with D long ones. -/
private theorem digit (P : PhaseBounds F m) (hu : 0 < u) (he : 0 ≤ E)
    {v : ℝ} (hv : 0 < v) (small : v ≤ u)
    (base : WindowStep F E u) (long : WindowStep F E (u + v))
    {q : ℕ} (le : q ≤ D) (X : ℝ) :
    F (X + (D * (u + v) - 8 * u ^ 2) - q * v) ≤
      F X + (16 * m * u ^ 2 + D * (E / u)) := by
  let Y := X + q * u - 4 * u ^ 2
  have a := block P base hu le_rfl (by linarith) he q X
  have b := block P long hu (by linarith) (by linarith) he (D - q) Y
  rw [Nat.cast_sub le] at b
  rw [show X + (D * (u + v) - 8 * u ^ 2) - q * v =
    Y + ((D : ℝ) - q) * (u + v) - 4 * u ^ 2 by unfold Y; ring]
  unfold Y at *
  linarith only [a, b]

/-- A common translation works for every displacement in [0,w].
At the last digit the one-sided slope absorbs the unrepresented tail. -/
theorem mesh (P : PhaseBounds F m) (hu : 0 < u) (he : 0 ≤ E) (hd : 1 ≤ (D : ℝ))
    (base : WindowStep F E u) (n : ℕ) {w : ℝ} (hw : 0 < w) (small : w ≤ u)
    (steps : ∀ i : ℕ, i < n → WindowStep F E (u + w / (D : ℝ) ^ (i + 1))) :
    ∃ T : ℝ, ∀ X d : ℝ, 0 ≤ d → d ≤ w →
      F (X + T - d) ≤ F X + n * (16 * m * u ^ 2 + D * (E / u)) + m * (w / (D : ℝ) ^ n) := by
  induction n generalizing w with
  | zero =>
    refine ⟨0, fun X d lo hi => ?_⟩
    simpa using (P.drop (X - d) X (by linarith)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left
        (show X - (X - d) ≤ w by linarith) P.mass) _)
  | succ n ih =>
    let v := w / D
    have dp : 0 < (D : ℝ) := by linarith
    have hv : 0 < v := by unfold v; positivity
    have eq : (D : ℝ) * v = w := mul_div_cancel₀ w dp.ne'
    have sm : v ≤ u := (div_le_self hw.le hd).trans small
    have long : WindowStep F E (u + v) := by simpa [v] using steps 0 (by omega)
    obtain ⟨T, fill⟩ := ih hv sm (by
      intro i hi
      rw [show v / D ^ (i + 1) = w / (D : ℝ) ^ (i + 1 + 1) by
        rw [pow_succ' (D : ℝ) (i+1), ← div_div]]
      exact steps (i+1) (by omega))
    refine ⟨D * (u + v) - 8 * u ^ 2 + T, fun X d lo hi => ?_⟩
    let q := ⌊d / v⌋₊
    have low : q * v ≤ d := (le_div_iff₀ hv).mp (Nat.floor_le (div_nonneg lo hv.le))
    have high : d ≤ (q + (1 : ℝ)) * v := (div_le_iff₀ hv).mp (Nat.lt_floor_add_one _).le
    have le : q ≤ D := Nat.cast_le (α := ℝ) |>.mp
      (le_of_mul_le_mul_right (low.trans (hi.trans_eq eq.symm)) hv)
    have a := digit P hu he hv sm base long le X
    have b := fill (X + (D * (u + v) - 8 * u ^ 2) - q * v) (d - q * v)
      (by linarith) (by linarith)
    rw [show X + (D * (u + v) - 8 * u ^ 2) - q * v + T - (d - q * v) =
      X + (D * (u + v) - 8 * u ^ 2 + T) - d by ring] at b
    rw [pow_succ' (D : ℝ) n, ← div_div, Nat.cast_succ]
    change _ ≤ _ + m * (v / (D : ℝ) ^ n)
    linarith only [a, b]

end SquarePacking.Covering.Sparse
