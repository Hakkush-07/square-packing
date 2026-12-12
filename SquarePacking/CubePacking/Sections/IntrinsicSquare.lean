module

public import SquarePacking.CubePacking.Sections.Orientation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Intrinsic square directions and horizontal cube edges -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.CubePacking.UnitCube

private theorem frame_dot (q : UnitCube) (x y : Point3) :
    ∑ j, q.frame.symm x j * q.frame.symm y j = ∑ j, x j * y j := by
  have h := q.orientation.inner_map_map (WithLp.toLp 2 y) (WithLp.toLp 2 x)
  change ∑ j, (q.orientation (WithLp.toLp 2 x)).ofLp j * (q.orientation (WithLp.toLp 2 y)).ofLp j
    = ∑ j, x j * y j
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply, star_trivial,
    dotProduct, WithLp.ofLp_toLp] using h

/-- Any orthonormal pair in the intrinsic section plane gives planar square directions
with these coordinate widths, regardless of the handedness of the cube frame. -/
theorem containsSquareAt_of_directions (q : UnitCube) (u v : Point3) (z : ℝ)
    (hu : ∑ j, u j * u j = 1) (hv : ∑ j, v j * v j = 1) (huv : ∑ j, u j * v j = 0)
    (hz₁ : ∑ j, q.verticalRow j * u j = 0) (hz₂ : ∑ j, q.verticalRow j * v j = 0)
    (hw : ∀ j, |u j| + |v j| ≤ 1)
    (hcap : 2 * |z - q.center 2| ≤ ∑ j, |q.verticalRow j| * (1 - (|u j| + |v j|))) :
    q.containsSquareAt z := by
  let U := q.frame.symm u
  let V := q.frame.symm v
  have hu₂ : U 2 = 0 := (q.height_displacement _).trans hz₁
  have hv₂ : V 2 = 0 := (q.height_displacement _).trans hz₂
  have hU := (q.frame_dot u u).trans hu
  have hV := (q.frame_dot v v).trans hv
  have hUV := (q.frame_dot u v).trans huv
  change ∑ j, U j * U j = 1 at hU
  change ∑ j, V j * V j = 1 at hV
  change ∑ j, U j * V j = 0 at hUV
  simp only [Fin.sum_univ_three, hu₂, hv₂, zero_mul, add_zero] at hU hV hUV
  let p : ℂ := ⟨U 0, U 1⟩
  have hnorm : ‖p‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    change √(U 0 ^ 2 + U 1 ^ 2) = 1
    simp [pow_two, hU]
  have hp : p ≠ 0 := by intro h; simp [h] at hnorm
  have hcos : Real.cos p.arg = U 0 := by rw [Complex.cos_arg hp, hnorm, div_one]
  have hsin : Real.sin p.arg = U 1 := by rw [Complex.sin_arg, hnorm, div_one]
  have hX : horizontalU p.arg = U := by
    ext j
    fin_cases j <;> simp [horizontalU, hcos, hsin, hu₂]
  let d := U 0 * V 1 - U 1 * V 0
  have hd : d ^ 2 = 1 := by
    change (U 0 * V 1 - U 1 * V 0) ^ 2 = 1
    calc
      _ = (U 0 * U 0 + U 1 * U 1) * (V 0 * V 0 + V 1 * V 1) -
          (U 0 * V 0 + U 1 * V 1) ^ 2 := by ring
      _ = _ := by rw [hU, hV, hUV]; norm_num
  have hdabs : |d| = 1 := by nlinarith [sq_abs d, abs_nonneg d, sq_nonneg (|d| - 1)]
  have hY : d • horizontalV p.arg = V := by
    ext j
    fin_cases j
    · change d * -Real.sin p.arg = V 0
      rw [hsin]; dsimp only [d]
      linear_combination V 0 * hU - U 0 * hUV
    · change d * Real.cos p.arg = V 1
      rw [hcos]; dsimp only [d]
      linear_combination V 1 * hU - U 1 * hUV
    · change d * 0 = V 2
      simp [hv₂]
  have hY' : d • q.frame (horizontalV p.arg) = v := by
    rw [← map_smul, hY, show V = q.frame.symm v from rfl, q.frame.apply_symm_apply]
  have hwidth (j : Fin 3) : q.squareWidth p.arg j = |u j| + |v j| := by
    have h := congrArg (fun t : Point3 => |t j|) hY'
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, hdabs, one_mul] at h
    simp only [squareWidth, hX, show U = q.frame.symm u from rfl, q.frame.apply_symm_apply, h]
  apply q.containsSquareAt_of_capacity p.arg z
  · intro j
    simpa only [hwidth] using hw j
  · simpa only [hwidth] using hcap

/-- With a horizontal intrinsic edge, use this edge and the transverse section
direction as the square sides. The whole admissible height interval fits their capacity. -/
theorem containsSquareAt_of_horizontal_edge (q : UnitCube) (ha : 0 ≤ q.verticalRow 0)
    (hb : 0 ≤ q.verticalRow 1) (hc : q.verticalRow 2 = 0)
    (hf : ∀ p ∈ q.closedTile, 0 ≤ p 2) (ht : q.center 2 ≤ 1) : q.containsSquareAt (7 / 8) := by
  let a := q.verticalRow 0
  let b := q.verticalRow 1
  have hu : a ^ 2 + b ^ 2 = 1 := by simpa [Fin.sum_univ_three, hc] using q.sum_sq_verticalRow
  have ha₀ : 0 ≤ a := ha
  have hb₀ : 0 ≤ b := hb
  have ha₁ : a ≤ 1 := by nlinarith [sq_nonneg b, sq_nonneg (a - 1)]
  have hb₁ : b ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg (b - 1)]
  have hlo : (a + b) / 2 ≤ q.center 2 := by
    simpa [Fin.sum_univ_three, hc] using q.height_above_floor hf
  have hs₀ : 1 ≤ a + b := by
    by_contra! h
    nlinarith [mul_nonneg ha₀ hb₀,
      mul_pos (show 0 < 1 - (a + b) by linarith) (show 0 < 1 + (a + b) by linarith)]
  have hs₁ : a + b ≤ 3 / 2 := by
    by_contra! h
    nlinarith [sq_nonneg (a - b),
      mul_pos (show 0 < a + b - 3 / 2 by linarith) (show 0 < a + b + 3 / 2 by linarith)]
  have hcap₁ : 1 / 4 ≤ a + b - 2 * a * b := by
    nlinarith [mul_nonneg (show 0 ≤ 3 / 2 - (a + b) by linarith)
      (show 0 ≤ a + b + 1 / 2 by linarith)]
  have hcap₂ : 7 / 4 - (a + b) ≤ a + b - 2 * a * b := by
    nlinarith [mul_nonneg (show 0 ≤ 3 / 2 - (a + b) by linarith)
      (show 0 ≤ a + b - 1 / 2 by linarith)]
  let u : Point3 := ![-b, a, 0]
  let v : Point3 := ![0, 0, 1]
  have hrow : q.verticalRow = ![a, b, 0] := by
    ext j
    fin_cases j
    · rfl
    · rfl
    · exact hc
  apply q.containsSquareAt_of_directions u v
  · simp [u, Fin.sum_univ_three]; nlinarith
  · simp [v, Fin.sum_univ_three]
  · simp [u, v, Fin.sum_univ_three]
  · simp [hrow, u, Fin.sum_univ_three]; ring
  · simp [hrow, v, Fin.sum_univ_three]
  · intro j
    fin_cases j <;> simp [u, v, abs_of_nonneg ha₀, abs_of_nonneg hb₀, ha₁, hb₁]
  · rw [hrow, Fin.sum_univ_three]
    change 2 * |7 / 8 - q.center 2| ≤ |a| * (1 - (|-b| + |0|)) + |b| * (1 - (|a| + |0|)) +
      |(0 : ℝ)| * (1 - (|0| + |1|))
    simp only [abs_neg, abs_of_nonneg ha₀, abs_of_nonneg hb₀, abs_zero, zero_mul, add_zero]
    rcases le_total (q.center 2) (7 / 8) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; nlinarith
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; nlinarith

end SquarePacking.CubePacking.UnitCube
