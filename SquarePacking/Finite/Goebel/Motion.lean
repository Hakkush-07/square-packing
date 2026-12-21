module

public import SquarePacking.Finite.Goebel.Rigidity

/-! # Counts and the continuous motion of the eight-square exception -/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel
open Real Set Finset

theorem stairs (a : ℕ) :
    4 * ∑ i ∈ range a, (a - i) = 2 * a * (a + 1) := by
  induction a with
  | zero => simp
  | succ a h =>
    rw [sum_range_succ',show (∑ x ∈ range a, (a+1-(x+1))) =
      ∑ x ∈ range a, (a-x) by simp]
    simp only [tsub_zero]
    nlinarith

/-- The next layer has floor(B) top tiles and one fewer on the right. -/
theorem layers (n k : ℕ) :
    n ^ 2 + ∑ i ∈ range k, ((n + i + 1) + (n + i)) = (n+k) ^ 2 := by
  induction k with
  | zero => simp
  | succ k h =>
    rw [sum_range_succ]
    nlinarith

theorem layers_65 (k : ℕ) :
    65 + ∑ i ∈ range k, ((8 + i + 1) + (8 + i)) = (8+k) ^ 2 + 1 := by
  have := layers 8 k
  omega

def eightSide (t : ℝ) := 2 + √2 * cos t
def offset (t : ℝ) := (cos t + sin t) / 2

/-- Centre in the diagonal frame and rotation in that frame. -/
def movingTile (a b t : ℝ) : Point × ℝ := ((a * offset t, b * offset t), t)

theorem continuous_motion (a b : ℝ) :
    Continuous eightSide ∧ Continuous (movingTile a b) := by
  unfold movingTile eightSide offset
  constructor <;> fun_prop

theorem improvement :
    eightSide 0 = 2 + √2 ∧ eightSide (π / 4) = 3 ∧
    StrictAntiOn eightSide (Icc 0 (π / 4)) ∧
    ∀ t ∈ Icc (0 : ℝ) (π / 4), 0 ≤ sin t ∧ sin t ≤ cos t ∧ sin t ^ 2 + cos t ^ 2 = 1 := by
  refine ⟨by simp [eightSide],?_,?_,?_⟩
  · rw [eightSide,cos_pi_div_four]
    linarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · intro x hx y hy h
    exact add_lt_add_right (mul_lt_mul_of_pos_left (cos_lt_cos_of_nonneg_of_le_pi hx.1
      (by linarith [hy.2,pi_pos]) h) (by positivity)) _
  intro t ht
  have h : t ≤ π := by linarith [ht.2,pi_pos]
  have up := sin_le_sin_of_le_of_le_pi_div_two (x := t) (y := π / 4)
    (by linarith [pi_pos,ht.1]) (by linarith [pi_pos]) ht.2
  have down := cos_le_cos_of_nonneg_of_le_pi ht.1 (by linarith [pi_pos]) ht.2
  rw [sin_pi_div_four] at up
  rw [cos_pi_div_four] at down
  exact ⟨sin_nonneg_of_nonneg_of_le_pi ht.1 h,up.trans down,sin_sq_add_cos_sq t⟩

end SquarePacking.Goebel
