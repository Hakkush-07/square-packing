module

public import SquarePacking.CubePacking.SideThree.Patch.Oblique.Parameters

/-! # Elimination of the longitudinal centre coordinate -/

-- The external check is an explicit hypothesis with no global instance.
set_option linter.concreteInstances false

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.Patch.Oblique
noncomputable section
open TwentyTwo

private theorem signed_le {j : ℝ} (hj : j = -1 ∨ j = 1) (x : ℝ) : j * x ≤ |x| := by
  rcases hj with rfl | rfl
  · simpa using neg_le_abs x
  · simpa using le_abs_self x

variable {R : Mat}

namespace Parameters
variable (p : Parameters R)

theorem forward_bound [Certificate] (hr : IsFrame R) (hL : 0 ≤ p.L) :
    31 / 40 * p.s * p.U * p.V + 11 / 40 * p.U * R 1 1 + |p.D| * margin R 0 ≤ (p.U + p.V) / 2 := by
  rw [p.two, margin, p.widthZ hr]
  have dl := p.dl
  rw [abs_of_nonneg hL] at dl ⊢
  rcases le_total 0 p.D with hd | hd
  · rw [abs_of_nonneg hd] at dl ⊢
    obtain ⟨j, hj, h⟩ := positive_minor dl p.uv p.cs true
    simp only [↓reduceIte] at h
    have a := le_abs_self (p.L * p.c * p.U + p.D * p.V)
    have b := signed_le hj (p.L * p.c * p.V - p.D * p.U)
    linarith only [h, mul_le_mul_of_nonneg_left (add_le_add a b) hd]
  · rw [abs_of_nonpos hd] at dl ⊢
    obtain ⟨j, hj, h⟩ := positive_minor dl p.uv p.cs false
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have a := signed_le hj (p.L * p.c * p.U + p.D * p.V)
    have b := le_abs_self (p.L * p.c * p.V - p.D * p.U)
    linarith only [h, mul_le_mul_of_nonpos_left (add_le_add a b) hd]

theorem backward_bound [Certificate] (hr : IsFrame R) (hL : p.L ≤ 0) (hy : 0 < R 1 1) :
    31 / 40 * p.s * p.U * p.V + 11 / 40 * p.U * R 1 1 - p.L * margin R 1 +
      |p.D| * margin R 0 ≤ (p.U + p.V) / 2 := by
  rw [p.two] at hy ⊢
  have hd : 0 ≤ p.D := by
    by_contra! hn
    linarith only [hy, mul_nonpos_of_nonpos_of_nonneg hL p.uv.left,
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos p.cs.left hn.le) p.uv.right]
  have dl := p.dl
  rw [abs_of_nonneg hd, abs_of_nonpos hL] at dl
  have h := negative_minor dl p.uv p.cs (by linarith only [hy])
  have wy : p.s*p.D + (p.c*p.D*p.U-p.L*p.V) + (p.c*p.D*p.V+p.L*p.U) ≤ width R 1 := by
    rw [p.widthY, abs_of_nonneg hd]
    exact add_le_add (add_le_add le_rfl (le_abs_self _)) (le_abs_self _)
  have wz : p.s*(-p.L) + (p.L*p.c*p.U+p.D*p.V) - (p.L*p.c*p.V-p.D*p.U) ≤ width R 0 := by
    rw [p.widthZ hr, abs_of_nonpos hL, sub_eq_add_neg]
    exact add_le_add (add_le_add le_rfl (le_abs_self _)) (neg_le_abs _)
  rw [abs_of_nonneg hd, margin, margin]
  linarith only [h, mul_le_mul_of_nonpos_left wy hL, mul_le_mul_of_nonneg_left wz hd,
    congrArg (fun t : ℝ => (p.U + p.V) * t) dl.unit]

theorem bound [Certificate] (hr : IsFrame R) {h : ℝ} (hh : 0 ≤ h) (hm : h ≤ margin R 1)
    (hy : 0 < R 1 1) :
    31/40*p.s*p.U*p.V + 11/40*p.U*R 1 1 - p.L*h + |p.D| * margin R 0 ≤ (p.U+p.V)/2 := by
  rcases le_total 0 p.L with hl | hl
  · linarith only [p.forward_bound hr hl, mul_nonneg hl hh]
  · linarith only [p.backward_bound hr hl hy, mul_le_mul_of_nonpos_left hm hl]

end Parameters

/-- The weighted sum of the two possible facet violations, after cancelling z. -/
theorem estimate [Certificate] (hr : IsFrame R) (ha : 0 < R 2 0) (hb : 0 < R 2 1)
    (hc : 0 ≤ R 2 2) {h : ℝ} (hh : 0 ≤ h) (hm : h ≤ margin R 1) :
    31 / 40 * R 2 0 * R 2 1 + 11 / 40 * R 2 0 * R 1 1 -
      (R 2 0 * R 1 1 - R 2 1 * R 1 0) * h + |R 1 2| * margin R 0 ≤ (R 2 0 + R 2 1) / 2 := by
  rcases le_or_gt (R 1 1) 0 with hy | hy
  · have m := sharp_chord_bound hr (j := 0) (k := 1) (l := 2) (by decide) (by decide) (by decide)
    rw [abs_of_pos ha, abs_of_pos hb] at m
    have e := neg_le_abs (R 2 0 * R 1 1 - R 2 1 * R 1 0)
    rw [hr.minor (by decide) (by decide : (1 : TwentyTwo.Axis) ≠ 0) (by decide)
      (by decide) (by decide : (1 : TwentyTwo.Axis) ≠ 2) (by decide)] at e
    linarith only [m, mul_le_mul_of_nonneg_right e hh,
      mul_le_mul_of_nonneg_left hm (abs_nonneg (R 0 2)), mul_nonpos_of_nonneg_of_nonpos ha.le hy,
      mul_le_mul_of_nonneg_right (show 31 / 40 ≤ sharpLength by linarith only [sharp_bounds.1])
        (mul_nonneg ha.le hb.le)]
  obtain ⟨p⟩ := parameters hr ha hb hc
  have hp := mul_le_mul_of_nonneg_left (p.bound hr hh hm hy) p.pos.le
  rw [p.first, p.second, p.unused, abs_neg, abs_mul, abs_of_pos p.pos,
    show p.s * p.U * R 1 1 - p.s * p.V * R 1 0 = p.s * p.L by rw [← p.minor]; ring]
  linarith only [hp]

end

end SquarePacking.CubePacking.Seventeen.Patch.Oblique
