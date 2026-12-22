module

public import SquarePacking.WastedSpace.TailProfiles.Loss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Translation and derivative costs at the intermediate smoothing scale -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace SquarePacking.WastedSpace.TailProfiles

open Real

theorem smoothing_costs {a s : ℝ} {n : ℕ} (P : Packing (Fin n) a a)
    (ep : 0 < P.waste) (sp : 0 < s) (sm : s ≤ 1) :
    let E := P.waste
    let R := E * s
    let T := E * (2 * s ^ 2)
    let h := 1 / (E ^ 2 * (s * √s))
    let U := 2 * (projection P s / E ^ 2) * variation P s
    1 ≤ E ^ 2 * h ∧
    T * R * h + T ^ 2 * h * (1 + R / E) ≤ 10 * loss P s ∧
    E ^ 2 * (1 * s ^ 2 + U) + (1 * R + 1 * (1 * R) ^ 2 + 1 * R / (E * h)) +
      (s ^ 2 + U) / h ≤ 9 * expense P s := by
  intro E R T h U
  let W := expense P s
  have he : 0 < E := ep
  have tp : 0 < √s := by positivity
  have hp : 0 < h := by unfold h; positivity
  have gp := projection_nonneg P s
  have vp := variation_nonneg P s
  have up : 0 ≤ U := by unfold U; positivity
  obtain ⟨wp, e, a₁, a₂, _, _, j, _⟩ := costs P ep sp sm
  have sj : s ≤ √s := by nlinarith [sq_sqrt sp.le]
  have v : s * √s ≤ 1 := (mul_le_of_le_one_left tp.le sm).trans (by nlinarith [sq_sqrt sp.le])
  have width : 1 ≤ E ^ 2 * h := by
    rw [show E ^ 2 * h = 1 / (s * √s) by unfold h; field_simp]
    exact (one_le_div (by positivity)).mpr v
  refine ⟨width, ?_, ?_⟩
  · have h₁ : T * R * h = 2 * (s * √s) := by
      unfold T R h
      field_simp
      rw [sq_sqrt sp.le]
    have h₂ : T ^ 2 * h = 4 * s * (s * √s) := by
      unfold T h
      field_simp
      rw [sq_sqrt sp.le]
      ring
    rw [h₁, h₂, show R / E = s by unfold R; field_simp]
    have aux := mul_le_mul_of_nonneg_left (mul_le_mul sm (by linarith : 1 + s ≤ 2)
      (by positivity) zero_le_one) (show 0 ≤ s * √s by positivity)
    linarith only [aux, j]
  · have hΛ : E ^ 2 * s ^ 2 ≤ W := by
      apply le_trans _ a₁
      rw [sq s]
      gcongr
    have hu : E ^ 2 * U ≤ 2 * W := by
      rw [show E ^ 2 * U = 2 * (projection P s * variation P s) by unfold U; field_simp]
      exact mul_le_mul_of_nonneg_left a₂ (by norm_num)
    have r : R ≤ W := by
      apply le_trans _ e
      apply (le_div_iff₀ (by positivity : 0 < s ^ 2)).mpr
      rw [show R * s ^ 2 = E * (s * s ^ 2) by unfold R; ring]
      exact mul_le_of_le_one_right he.le
        ((mul_le_of_le_one_left (sq_nonneg _) sm).trans (by nlinarith))
    have r₂ : R ^ 2 ≤ W := by simpa only [R, mul_pow] using hΛ
    have hh : 1 / h ≤ E ^ 2 := (div_le_iff₀ hp).mpr width
    have rh : R / (E * h) ≤ W := by
      rw [show R / (E * h) = s * (E ^ 2 * (s * √s)) by unfold R h; field_simp]
      exact (mul_le_of_le_one_left (by positivity) sm).trans a₁
    have wh := mul_le_mul_of_nonneg_left hh (add_nonneg (sq_nonneg s) up)
    rw [← mul_div_assoc, mul_one] at wh
    simp only [one_mul]
    change _ ≤ 9 * W
    linarith only [hΛ, hu, r, r₂, rh, wh]

end SquarePacking.WastedSpace.TailProfiles
