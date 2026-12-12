module

public import SquarePacking.CubePacking.SideThree.Patch.Long
public import SquarePacking.CubePacking.SideThree.Incidence
public import SquarePacking.CubePacking.SideThree.Patch.Oblique

/-! # The middle vertex of an edge rectangle -/

@[expose] public section
-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking.Seventeen.EdgeSegments

open TwentyTwo

noncomputable section
open Nineteen Patch

variable {R : Mat} {x y z t u v : ℝ}

theorem interval {a b : ℝ} (ha : Inside R u v a) (hb : Inside R u v b)
    (ht : a ≤ t) (ht' : t ≤ b) : Inside R u v t := by
  intro j
  have h₁ := abs_le.mp (ha j)
  have h₂ := abs_le.mp (hb j)
  rw [abs_le]
  rcases le_total 0 (R 2 j) with hp | hp
  · constructor <;> linarith only [h₁.1, h₂.2, mul_le_mul_of_nonneg_left ht hp,
      mul_le_mul_of_nonneg_left ht' hp]
  · constructor <;> linarith only [h₁.2, h₂.1, mul_le_mul_of_nonpos_left ht hp,
      mul_le_mul_of_nonpos_left ht' hp]

/-- Align the last axis with the displacement (0, 1/10, 4/5). -/
private def turn (s : ℝ) : Mat := !![1, 0, 0; 0, 8*s, -s; 0, s, 8*s]

private theorem turned (hr : IsFrame R) {s : ℝ} (hs : 65 * s ^ 2 = 1) :
    IsFrame (turn s * R) := by
  unfold IsFrame at *
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R, hr, Matrix.one_mul]
  apply frame_of_rows
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [turn, Fin.sum_univ_three] <;> linarith

private theorem unturn {s : ℝ} (hs : 65 * s ^ 2 = 1)
    (h : Inside (turn s * R) u ((8 * v - z) * s) ((v + 8 * z) * s)) :
    Inside R u v z := by
  intro j
  have e : (turn s * R) 0 j * u + (turn s * R) 1 j * ((8 * v - z) * s) +
      (turn s * R) 2 j * ((v + 8 * z) * s) =
      R 0 j * u + R 1 j * v + R 2 j * z := by
    simp [turn, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination (R 1 j * v + R 2 j * z) * hs
  rw [← e]
  exact h j

/-- The shift and the middle vertex cannot both be missed. For nonnegative
offsets interpolate between two chords. For negative offsets take one chord
parallel to the line joining the points. -/
theorem middle_or_shift [Patch.Oblique.Certificate] (hr : IsFrame R) (hu : |u| ≤ margin R 0)
    (hl : -(13 / 100) ≤ v) (hv : v ≤ margin R 1)
    (hlo : -(3 / 10) ≤ z) (hhi : z ≤ 7 / 10) :
    Inside R u v z ∨ Inside R u (v - 1 / 10) (z - 4 / 5) := by
  have hv' : |v| ≤ margin R 1 := abs_le.mpr ⟨by linarith only [hl, (hr.margin_bounds 1).1], hv⟩
  rcases le_total z (3 / 10) with h | h
  · exact .inl (boxZ hr hu hv' (abs_le.mpr ⟨hlo, h⟩))
  have hz : 0 ≤ z := by linarith
  rcases le_total z (1 / 2) with hz' | hz'
  case inr =>
    right
    have ht : |z - 4 / 5| ≤ 3 / 10 := abs_le.mpr ⟨by linarith, by linarith⟩
    rcases le_total 0 v with hn | hn
    · exact boxZ hr hu (by rw [abs_le]; constructor <;> linarith [(hr.margin_bounds 1).1]) ht
    apply inside_disk_393 hr hu
    linarith only [sq_within (x := v - 1 / 10) (r := 23 / 100) (by linarith) (by linarith),
      sq_within (abs_le.mp ht).1 (abs_le.mp ht).2]
  by_cases miss : Inside R u v z
  · exact .inl miss
  right
  rcases le_total 0 v with hn | hn
  · have a := Oblique.hit hr hu hn hv hz hz' miss
    have b := (sharp_chord_hits hr hu hv' hz (show z ≤ 57 / 70 by linarith)
      (by linarith only [sharp_bounds.1])).resolve_left miss
    intro j
    have ha := abs_le.mp (a j)
    have hb := abs_le.mp (b j)
    rw [abs_le]
    constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2]
  let s := Real.sqrt (1 / 65)
  have hs : 65 * s ^ 2 = 1 := by
    rw [show s ^ 2 = 1 / 65 from Real.sq_sqrt (by norm_num)]
    norm_num
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hs₁ : s ≤ 1 / 8 := by nlinarith
  let w := (8 * v - z) * s
  let t := (v + 8 * z) * s
  have ht : 0 ≤ t := mul_nonneg (by linarith) hs₀
  have ht' : t ≤ 4 * s := mul_le_mul_of_nonneg_right (by linarith) hs₀
  have hw : |w| ≤ 1 / 5 := by
    unfold w
    rw [abs_mul, abs_of_nonneg hs₀]
    have h₁ : |8 * v - z| ≤ 77 / 50 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith only [mul_le_mul_of_nonneg_right h₁ hs₀, hs₁]
  have hR := turned hr hs
  have hu' : |u| ≤ margin (turn s * R) 0 := by
    simpa [margin, width, turn, Matrix.mul_apply, Fin.sum_univ_three] using hu
  have hit := (long_chord_hits hR hu' hw ht (by linarith)).resolve_left
    (fun h₀ => miss (unturn hs h₀))
  have hc := inside_rectangle hR hu' (show |w| ≤ 3 / 10 by linarith)
    (show |(0 : ℝ)| ≤ margin (turn s * R) 2 by simpa using hR.margin_nonneg 2)
  apply unturn hs
  rw [show (8 * (v - 1 / 10) - (z - 4 / 5)) * s = w by unfold w; ring,
    show (v - 1 / 10 + 8 * (z - 4 / 5)) * s = t - 13 / 2 * s by unfold t; ring]
  exact interval hit hc (by linarith) (by linarith)

end
end SquarePacking.CubePacking.Seventeen.EdgeSegments
