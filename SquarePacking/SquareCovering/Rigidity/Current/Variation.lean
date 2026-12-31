module

public import SquarePacking.SquareCovering.Rigidity.Current.OwnerEquation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Variation and mass of the transport coefficients -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

namespace Current

variable {n m : ℕ} {t : Fin n → UnitSquare} {d : TransportDirection} {L A B : ℝ}
  {f : Point → ℝ}

theorem Moves.prod {a b : Point → ℝ} {D : ℝ} (ha : Moves a A) (hb : Moves b B)
    (ma : Measurable a) (mb : Measurable b) (ba : ∀ p, ‖a p‖ ≤ D) (bb : ∀ p, ‖b p‖ ≤ 1)
    (hd : 0 ≤ D) : Moves (a * b) (A + D * B) := by
  intro k hk w hw
  have x := ha k hk w hw
  have y := hb k hk w hw
  have z : Measurable (fun p => (a * b) (p - w) - (a * b) p) :=
    ((ma.mul mb).comp (measurable_id.sub measurable_const)).sub (ma.mul mb)
  apply Cost.of_le z.aestronglyMeasurable (x.int.norm.add (y.int.norm.const_mul D))
  · apply ae_of_all
    intro p
    change ‖a (p - w) * b (p - w) - a p * b p‖ ≤
      ‖a (p - w) - a p‖ + D * ‖b (p - w) - b p‖
    rw [show a (p - w) * b (p - w) - a p * b p =
      (a (p - w) - a p) * b (p - w) + a p * (b (p - w) - b p) by ring]
    apply (norm_add_le ..).trans
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (bb _))
      (mul_le_mul_of_nonneg_right (ba _) (norm_nonneg _))
  · simp only [Pi.add_apply, integral_add x.int.norm (y.int.norm.const_mul D),
      integral_const_mul]
    linarith only [x.le, mul_le_mul_of_nonneg_left y.le hd]

theorem Moves.adjust {a : Point → ℝ} (h : Moves a A) : Moves (Current.adjust a) A :=
  fun k hk w hw => (h k hk w hw).congr fun p => by simp [Current.adjust]

theorem measurable_weight (t : Fin n → UnitSquare) (L : ℝ) (m : ℕ)
    (d : TransportDirection) : Measurable (weight t L m d) := by
  have h : LipschitzWith ⟨8 * √(m : ℝ), by positivity⟩ (cut m) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [Real.dist_eq, Real.dist_eq]
    exact (cut_lip m a b).trans (mul_le_mul_of_nonneg_left
      (orientationDist_le_abs_sub a b) (by positivity))
  exact h.continuous.measurable.comp (angle_measurable ..)

theorem weight_norm (t : Fin n → UnitSquare) (L : ℝ) (m : ℕ)
    (d : TransportDirection) (p : Point) : ‖weight t L m d p‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (show 0 ≤ weight t L m d p from (cut_range ..).1)]
  exact (cut_range ..).2

theorem velocity_norm (t : Fin n → UnitSquare) (L : ℝ) (m : ℕ)
    (d : TransportDirection) (p : Point) : ‖velocity t L m d p‖ ≤ radius m := by
  rw [Real.norm_eq_abs]
  exact slope_bound ..

theorem rate_norm (t : Fin n → UnitSquare) (L : ℝ) (m : ℕ)
    (d : TransportDirection) (p : Point) : ‖rate (velocity t L m d p)‖ ≤ radius m ^ 2 := by
  rw [Real.norm_of_nonneg (rate_nonneg _)]
  apply (rate_sq _).trans
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (slope_bound ..) 2

theorem measurable_rate : Measurable rate := by unfold rate; fun_prop

/-- The square of the projected angle is controlled by a product of
one row and one column integral. This term is the source of E²/R. -/
theorem rate_mass (h : Control t L f) (hl : 0 ≤ L) (c : Covers t (rect L L))
    (m : ℕ) (d : TransportDirection) :
    Cost ((rate ∘ velocity t L m d) * weight t L m d) (16 * (∫ p, f p) ^ 2) := by
  let F (p : Point) := Control.col f p.1 * Control.row f p.2
  have fi : Integrable F := h.cols.1.mul_prod h.rows.1
  have value : (∫ p, F p) = (∫ p, f p) ^ 2 := by
    unfold F
    rw [Measure.volume_eq_prod, integral_prod_mul, h.cols.2, h.rows.2, sq]
    rfl
  have i := (physical_preserves d).integrable_comp_of_integrable fi
  have b := velocity_measurable t L m d
  have w := measurable_weight t L m d
  apply Cost.of_le (((measurable_rate.comp b).mul w).aestronglyMeasurable) (i.const_mul 16)
  · filter_upwards [(physical_preserves d).quasiMeasurePreserving.ae
      (h.projections hl c)] with p proj
    change ‖rate (velocity t L m d p) * weight t L m d p‖ ≤ 16 * F (d.physical p)
    rw [norm_mul]
    apply (mul_le_of_le_one_right (norm_nonneg _) (weight_norm ..)).trans
    rw [Real.norm_of_nonneg (rate_nonneg _)]
    apply (rate_sq _).trans
    by_cases e : p ∈ rect L L
    · obtain ⟨j, hj⟩ := mem_iUnion.mp (c.union_owned.symm ▸ (physical_rect d L p).mpr e :
        d.physical p ∈ ⋃ j, owned t L j)
      obtain ⟨x, y⟩ := proj j (owned_subset t L j hj).2
      have est := slope_lip m d (t j).angle 0
      rw [slope_zero, sub_zero, ← UnitSquare.inclination_eq_orientationDist] at est
      rw [velocity, Function.comp_apply, angle, ownerAngle_eq hj, ← sq_abs]
      apply (pow_le_pow_left₀ (abs_nonneg _) est 2).trans
      unfold F
      linarith only [mul_le_mul x y (t j).inclination_nonneg (h.col_nonneg _)]
    rw [velocity, Function.comp_apply, angle_off t d e, slope_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by norm_num) (mul_nonneg (h.col_nonneg _) (h.row_nonneg _))
  · rw [integral_const_mul]
    exact (congrArg ((16 : ℝ) * ·) (((physical_preserves d).integral_comp
      (physical_emb d) F).trans value)).le

end Current

end Rigidity

end SquarePacking.SquareCovering
