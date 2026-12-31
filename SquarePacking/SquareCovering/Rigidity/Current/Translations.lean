module

public import SquarePacking.SquareCovering.Rigidity.Current.Cost
public import SquarePacking.SquareCovering.Rigidity.Current.Coefficients
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrated translation bounds for functions of the owner angle -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

namespace Current

variable {n m : ℕ} {t : Fin n → UnitSquare} {L D : ℝ} {d : TransportDirection} {f : Point → ℝ}

/-- A coefficient may jump inside a unit step. A translation is
charged by subdividing into steps of length at most one. -/
def Moves (b : Point → ℝ) (A : ℝ) : Prop :=
  ∀ (k : ℕ), 0 < (k : ℝ) → ∀ w : Point, ‖w‖ ≤ k →
    Cost (fun p => b (p - w) - b p) (k * A)

theorem moves_of_unit {b : Point → ℝ}
    (h : ∀ w : Point, ‖w‖ ≤ 1 → Cost (fun p => b (p - w) - b p) D) : Moves b D := by
  intro k hk w le
  let v := (k : ℝ)⁻¹ • w
  have u : ‖v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk.le), inv_mul_le_iff₀ hk, mul_one]
    exact le
  have step (j : ℕ) : Cost (fun p => b (p - (j : ℝ) • v) - b p) (j * D) := by
    induction j with
    | zero => simpa using (Cost.zero (E := ℝ))
    | succ j ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_comm ((j : ℝ) * D)]
      apply (((h v u).shift ((j : ℝ) • v)).add ih).congr
      intro p
      rw [add_smul, one_smul, ← sub_sub]
      ring
  simpa only [v, smul_inv_smul₀ hk.ne'] using step k

theorem moves_angle (h : Control t L f) (hl : 0 ≤ L) (c : Covers t (rect L L))
    (d : TransportDirection) {b : ℝ → ℝ} (hd : 0 ≤ D)
    (lip : ∀ a a', |b a - b a'| ≤ D * orientationDist a a') :
    Moves (b ∘ angle t L d) (D * ∫ p, f p) := by
  have mb : Measurable (b ∘ angle t L d) := by
    have lb : LipschitzWith ⟨D, hd⟩ b := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.dist_eq, Real.dist_eq]
      exact (lip x y).trans (mul_le_mul_of_nonneg_left (orientationDist_le_abs_sub x y) hd)
    exact lb.continuous.measurable.comp (angle_measurable ..)
  apply moves_of_unit
  intro w hw
  have hi := (physical_preserves d).integrable_comp_of_integrable h.integrable
  have eq : (∫ p, D * f (d.physical p)) = D * ∫ p, f p := by
    rw [integral_const_mul, (physical_preserves d).integral_comp (physical_emb d)]
  apply Cost.of_le ((mb.comp (measurable_id.sub measurable_const)).sub mb).aestronglyMeasurable
    (hi.const_mul D) _ eq.le
  apply ae_of_all
  intro p
  have v : d.physical (p - w) ∈ disk (d.physical p) 4 := by
    have x : ‖d.physical (p - w) - d.physical p‖ ≤ 1 := by
      rw [← map_sub, sub_right_comm, sub_self, zero_sub, d.physical.norm_map, norm_neg]
      exact hw
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at x
    exact near_disk (by
      change max |(d.physical (p - w)).1 - (d.physical p).1|
        |(d.physical (p - w)).2 - (d.physical p).2| ≤ 1 at x
      linarith only [(max_le_iff.mp x).1, (max_le_iff.mp x).2])
  have u : d.physical p ∈ disk (d.physical p) 4 := near_disk (by simp)
  rw [Real.norm_eq_abs]
  exact (lip _ _).trans (mul_le_mul_of_nonneg_left
    (h.compare v u (c.label hl _) (c.label hl _)) hd)

def cut (m : ℕ) (a : ℝ) := max 0 (1 - 8 * √(m : ℝ) * orientationDist a 0)

theorem cut_range (m : ℕ) (a : ℝ) : cut m a ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left .., max_le zero_le_one (sub_le_self _ (by unfold orientationDist; positivity))⟩

theorem cut_tile (m : ℕ) (q : UnitSquare) : cut m q.angle = mask m q := by
  rw [cut, mask, q.inclination_eq_orientationDist]

theorem cut_lip (m : ℕ) (a b : ℝ) :
    |cut m a - cut m b| ≤ 8 * √(m : ℝ) * orientationDist a b := by
  have x := mul_le_mul_of_nonneg_left (orientationDist_triangle a b 0)
    (by positivity : 0 ≤ 8 * √(m : ℝ))
  have y := mul_le_mul_of_nonneg_left (orientationDist_triangle b a 0)
    (by positivity : 0 ≤ 8 * √(m : ℝ))
  rw [show orientationDist b a = orientationDist a b by simp only [orientationDist, dist_comm]] at y
  have p : 0 ≤ 8 * √(m : ℝ) * orientationDist a b := by unfold orientationDist; positivity
  rw [abs_le, cut, cut, sub_le_iff_le_add, ← sub_le_iff_le_add']
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

theorem rate_lift (m : ℕ) (d : TransportDirection) (a b : ℝ) :
    |rate (slope m d a) - rate (slope m d b)| ≤ 4 * radius m * orientationDist a b := by
  apply (rate_lip (slope_bound ..) (slope_bound ..)).trans
  exact (mul_le_mul_of_nonneg_left (slope_lip ..) (radius_nonneg m)).trans_eq (by ring)

end Current

end Rigidity

end SquarePacking.SquareCovering
