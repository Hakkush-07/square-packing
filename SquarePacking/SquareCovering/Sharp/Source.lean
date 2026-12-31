module

public import SquarePacking.SquareCovering.Sharp.Material
public import SquarePacking.SquareCovering.Sharp.Contacts
public import SquarePacking.WastedSpace.SharpWaste.SourceCompare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The capped secant prediction on every incident tile -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s l r : ℝ}
  {d : TransportDirection} {H : ℝ} {p : Point} {i : Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))}

def source (t : Fin n → UnitSquare) (L δ H : ℝ) (d : TransportDirection) (p : Point) :=
  (Real.cos (min ‖vector t L δ (d.physical p)‖ H))⁻¹ - 1

theorem source_cos {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) : 1 / 2 ≤ Real.cos x := by
  linarith only [Real.one_sub_sq_div_two_le_cos (x := x), pow_le_one₀ hx h (n := 2)]

theorem source_continuous (t : Fin n → UnitSquare) (L : ℝ) (hp : 0 < δ)
    (hs : δ ≤ Real.pi / 8) (hh : 0 ≤ H) (hh' : H ≤ 1) (d : TransportDirection) :
    Continuous (source t L δ H d) := by
  have cg := ((vector_continuous t L hp hs).comp d.physical.continuous).norm
  apply ((Real.continuous_cos.comp (cg.min continuous_const)).inv₀ _).sub continuous_const
  intro z
  exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    (source_cos (le_min (norm_nonneg _) hh) ((min_le_right ..).trans hh')))

theorem source_bounds (t : Fin n → UnitSquare) (L δ : ℝ) (hh : 0 ≤ H) (hh' : H ≤ 1)
    (d : TransportDirection) (z : Point) : source t L δ H d z ∈ Icc 0 (H ^ 2) := by
  let x := min ‖vector t L δ (d.physical z)‖ H
  have nx : 0 ≤ x := le_min (norm_nonneg _) hh
  have ux : x ≤ H := min_le_right ..
  have hc := source_cos nx (ux.trans hh')
  have pc : 0 < Real.cos x := by linarith
  change 0 ≤ (Real.cos x)⁻¹ - 1 ∧ (Real.cos x)⁻¹ - 1 ≤ H ^ 2
  rw [← one_div, sub_nonneg, one_le_div pc, sub_le_iff_le_add, div_le_iff₀ pc]
  refine ⟨Real.cos_le_one _, ?_⟩
  linarith only [Real.one_sub_sq_div_two_le_cos (x := x), pow_le_pow_left₀ nx ux 2,
    mul_le_mul_of_nonneg_left hc (sq_nonneg H)]

private theorem rate {θ g v w : ℝ} (hc : 1 / 2 ≤ Real.cos θ) (hg : g ∈ Icc 0 1)
    (hf : |v - Real.tan θ| ≤ 864 * w) (ha : |g - abs θ| ≤ 144 * w) :
    |1 - Real.cos θ - v * Real.sin θ + ((Real.cos g)⁻¹ - 1)| ≤ 1440 * w := by
  have he : 1 - Real.cos θ - v * Real.sin θ =
      1 - (Real.cos θ)⁻¹ - (v - Real.tan θ) * Real.sin θ := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [show Real.cos θ ≠ 0 by linarith]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have a := source_cos hg.1 hg.2
  have b := (Real.abs_cos_sub_cos_le g |θ|).trans ha
  rw [Real.cos_abs] at b
  have pos : 1 / 2 * (1 / 2) ≤ Real.cos g * Real.cos θ :=
    mul_le_mul a hc (by norm_num) (by linarith)
  have nw : 0 ≤ w := by linarith [abs_nonneg (g - |θ|)]
  have diff : |(Real.cos g)⁻¹ - (Real.cos θ)⁻¹| ≤ 576 * w := by
    rw [inv_sub_inv (by linarith) (by linarith), abs_div, abs_sub_comm (Real.cos θ),
      abs_of_pos (by linarith : 0 < Real.cos g * Real.cos θ), div_le_iff₀ (by linarith)]
    linarith only [b, mul_le_mul_of_nonneg_left pos nw]
  rw [he, show 1 - (Real.cos θ)⁻¹ - (v - Real.tan θ) * Real.sin θ + ((Real.cos g)⁻¹ - 1) =
    ((Real.cos g)⁻¹ - (Real.cos θ)⁻¹) - (v - Real.tan θ) * Real.sin θ by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  linarith only [diff, hf, mul_le_of_le_one_right (abs_nonneg (v - Real.tan θ))
    (Real.abs_sin_le_one θ)]

theorem tile_rate (c : Covers t (rect L L)) (hl : 0 ≤ L) {f : Point → ℝ} (h : Control t L f)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (hh : H ≤ δ / 4)
    (act : ‖vector t L δ (d.physical p)‖ ≤ H) (hit : d.physical p ∈ (complete t L i).closedTile) :
    let θ := (d.sectionTile (complete t L i)).angle
    |1 - Real.cos θ - (-d.sectionVelocity (speed t L δ) p) * Real.sin θ + source t L δ H d p| ≤
      1440 * f (d.physical p) := by
  intro θ
  obtain ⟨a, b⟩ := active_comparison c hl h hp hs (incident_near hit) (act.trans hh)
  rw [source, min_eq_left act]
  apply rate
  · rw [← Real.cos_abs, d.abs_sectionTile_angle, ← UnitSquare.abs_signedAngle, Real.cos_abs]
    exact cos_half _
  · exact ⟨norm_nonneg _, by linarith [Real.pi_le_four]⟩
  · rwa [section_tangent_error]
  · rwa [d.abs_sectionTile_angle]

end SquarePacking.SquareCovering.Sharp
