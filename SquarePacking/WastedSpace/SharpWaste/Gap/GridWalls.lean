module

public import SquarePacking.WastedSpace.SharpWaste.Gap.GridTravel
import Mathlib.Tactic.Linarith

/-! # Margins near the two walls and the dividing column -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans

namespace CoverGrid

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}
    {L γ D H W A : ℝ} {N k : ℕ} {c : ℕ → ℝ}

def edge (G : TransverseFlow w r) (A H a b t : ℝ) :=
  2 * (A * (height G a b t + 4 * H))

/-- Only the height at the given edge is charged. -/
theorem near_edge {e q a b x : ℝ}
    (na : 0 ≤ A) (slow : ∀ z, |w z| ≤ A) (width : A * (2 * W) ≤ H)
    (small : margin G A H a b e ≤ W / 2)
    (hx : |x - e| ≤ W) (out : edge G A H a b q ≤ |x - q|) :
    2 * margin G A H a b e ≤ |x - q| := by
  by_cases far : W ≤ |x - q|
  · linarith
  have d := local_height (G := G) na slow width
    (show |q - e| ≤ 2 * W by linarith [abs_sub_le q x e,abs_sub_comm q x]) a b
  unfold edge at out
  unfold margin
  linarith only [out,mul_le_mul_of_nonneg_left d na]

def left (W m e : ℝ) := max 0 (e - W) + m
def right (L W m e : ℝ) := min L (e + 2 * W) - m

theorem horizontal_room {e m : ℝ} (he : e ∈ Icc 0 L) (pw : 0 < W) (long : 2 * W ≤ L)
    (small : 4 * m + 3 ≤ W) :
    left W m e + 2 * m + 3 ≤ right L W m e := by
  unfold left right
  rcases le_total (e - W) 0 with h | h
  · rw [max_eq_left h,le_sub_iff_add_le]
    exact le_min (by linarith [he.2,he.1]) (by linarith [he.1])
  rw [max_eq_right h,le_sub_iff_add_le]
  exact le_min (by linarith [he.2]) (by linarith [he.1,he.2])

theorem inner {e x a b : ℝ} (na : 0 ≤ A) (slow : ∀ z, |w z| ≤ A)
    (width : A * (2 * W) ≤ H) (hx : x ∈ Icc e (e + W)) (board : x ∈ Icc 0 L)
    (small : 4 * margin G A H a b e + 3 ≤ W)
    (lo : edge G A H a b 0 ≤ x) (hi : edge G A H a b L ≤ L - x) :
    let m := margin G A H a b e
    x ∈ Icc (left W m e + m) (right L W m e - m) := by
  intro m
  have dist : |x - e| ≤ W := abs_le.mpr ⟨by linarith [hx.1,hx.2],by linarith [hx.2]⟩
  have tight : m ≤ W / 2 := by unfold m; linarith [hx.1,hx.2]
  have lower := near_edge na slow width tight dist (q := 0) (by
    simpa [abs_of_nonneg board.1] using lo)
  have upper := near_edge na slow width tight dist (q := L) (by
    rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr board.2)])
  rw [sub_zero,abs_of_nonneg board.1] at lower
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr board.2)] at upper
  change 4 * m + 3 ≤ W at small
  change 2 * m ≤ _ at lower upper
  unfold left right
  constructor
  · rw [← le_sub_iff_add_le,← le_sub_iff_add_le]
    exact max_le (by linarith) (by linarith [hx.1,hx.2])
  rw [le_sub_iff_add_le,le_sub_iff_add_le]
  exact le_min (by linarith) (by linarith [hx.1,hx.2])

end CoverGrid

end SquarePacking.WastedSpace.SharpWaste.Gap
