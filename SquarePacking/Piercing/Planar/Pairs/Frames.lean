module

public import SquarePacking.Piercing.Planar.Frame
import Mathlib.Tactic.LinearCombination

/-! # Three orientations detect every close pair

For a separation below 1.14 one of the three square frames, at angles
0 and ±30 degrees, has both projected differences at most 0.99. In that
frame the two regions of square centres overlap by at least 0.01².
-/

public section
noncomputable section
namespace SquarePacking.Piercing.Planar

open HypercubePacking

private def c : ℝ := Real.sqrt 3 / 2

private theorem c_pos : 0 < c := by unfold c; positivity

private theorem c_sq : c ^ 2 = 3 / 4 := by
  rw [c, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private def tilt (s : ℝ) (hs : s ^ 2 = 1 / 4) : Frame :=
  .ofCosSin c s (by rw [c_sq, hs]; norm_num)

/-- The original frame and its two rotations by thirty degrees. -/
def frames : Fin 3 → Frame :=
  ![.refl ℝ _, tilt (1 / 2) (by norm_num), tilt (-1 / 2) (by norm_num)]

private theorem tilt_bound (s : ℝ) (hs : s ^ 2 = 1 / 4) {p q : Point 2}
    (hx : |c * (p 0 - q 0) - s * (p 1 - q 1)| ≤ 0.99)
    (hy : |s * (p 0 - q 0) + c * (p 1 - q 1)| ≤ 0.99) :
    ∀ j, |project (tilt s hs) p j - project (tilt s hs) q j| ≤ 0.99 := by
  rw [Fin.forall_fin_two]
  constructor
  · change |(c * p 0 - s * p 1) - (c * q 0 - s * q 1)| ≤ _
    convert hx using 2
    ring
  · change |(s * p 0 + c * p 1) - (s * q 0 + c * q 1)| ≤ _
    convert hy using 2
    ring

/-- When the first coordinate is large, either sign of the rotation works
for the second coordinate. The first coordinate chooses the sign. -/
private theorem large {x y : ℝ} (h : x ^ 2 + y ^ 2 < (1.14 : ℝ) ^ 2) (hx : 0.99 < |x|) :
    (|c * x - 1 / 2 * y| ≤ 0.99 ∧ |1 / 2 * x + c * y| ≤ 0.99) ∨
    (|c * x - -1 / 2 * y| ≤ 0.99 ∧ |-1 / 2 * x + c * y| ≤ 0.99) := by
  have cy : 1.5 * |x| + c * |y| ≤ 1.98 := by
    have dot : (1.5 * |x| + c * |y|) ^ 2 + (c * |x| - 1.5 * |y|) ^ 2 =
        3 * (x ^ 2 + y ^ 2) := by
      conv_rhs => rw [← sq_abs x, ← sq_abs y]
      linear_combination (|x| ^ 2 + |y| ^ 2) * c_sq
    apply (sq_le_sq₀ (by positivity [c_pos]) (by norm_num)).mp
    linarith only [h, dot, sq_nonneg (c * |x| - 1.5 * |y|)]
  have second (s : ℝ) (hs : |s| = 1 / 2) : |s * x + c * y| ≤ 0.99 := by
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul, hs, abs_of_pos c_pos]
    linarith only [cy, hx]
  have first : |c * x| ≤ 0.99 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs, mul_pow, c_sq]
    linarith only [h, sq_nonneg y]
  have half : |1 / 2 * y| ≤ 0.99 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs, mul_pow]
    linarith only [h, sq_nonneg x]
  by_cases ha : |c * x - 1 / 2 * y| ≤ 0.99
  · exact .inl ⟨ha, second _ (by norm_num)⟩
  · refine .inr ⟨?_, second _ (by norm_num)⟩
    rw [abs_le]
    rcases lt_abs.mp (lt_of_not_ge ha) with hh | hh <;> constructor <;>
      linarith only [hh, abs_le.mp first, abs_le.mp half]

theorem close_frame {p q : Point 2}
    (h : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 < (1.14 : ℝ) ^ 2) :
    ∃ i, ∀ j, |project (frames i) p j - project (frames i) q j| ≤ 0.99 := by
  by_cases hx : |p 0 - q 0| ≤ 0.99
  · by_cases hy : |p 1 - q 1| ≤ 0.99
    · exact ⟨0, Fin.forall_fin_two.mpr ⟨hx, hy⟩⟩
    rw [add_comm] at h
    rcases large h (lt_of_not_ge hy) with ⟨a, b⟩ | ⟨a, b⟩
    · refine ⟨2, tilt_bound (-1 / 2) (by norm_num) ?_ ?_⟩
      · convert b using 2; ring
      · convert a using 2; ring
    · refine ⟨1, tilt_bound (1 / 2) (by norm_num) ?_ ?_⟩
      · convert b using 2; ring
      · convert a using 2; ring
  · rcases large h (lt_of_not_ge hx) with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨1, tilt_bound (1 / 2) (by norm_num) a b⟩
    · exact ⟨2, tilt_bound (-1 / 2) (by norm_num) a b⟩

end SquarePacking.Piercing.Planar
