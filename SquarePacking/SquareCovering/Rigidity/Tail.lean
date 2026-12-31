module

public import SquarePacking.SquareCovering.Rigidity.Vertical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The weighted stripe test only needs the energy of small tilts -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

open Control

variable {n : ℕ} {t : Fin n → UnitSquare} {L T : ℝ} {f : Point → ℝ}

/-- Squared tilt up to a prescribed threshold. -/
def truncated (u g : ℝ) := if g ≤ u then g ^ 2 else 0

def energy (t : Fin n → UnitSquare) (L u : ℝ) :=
  ∫ p in rect L L, truncated u (meshTilt t L p)

theorem truncated_nonneg (u g : ℝ) : 0 ≤ truncated u g := by
  unfold truncated
  split <;> positivity

theorem energy_nonneg (t : Fin n → UnitSquare) (L u : ℝ) : 0 ≤ energy t L u :=
  integral_nonneg fun _ => truncated_nonneg _ _

theorem truncated_integrable (h : Control t L f) (hl : 0 ≤ L) (c : Covers t (rect L L))
    (u : ℝ) : Integrable fun p => truncated u (meshTilt t L p) :=
  (h.mesh_energy c hl).1.indicator (measurableSet_le (measurable_meshTilt t L) measurable_const)

private theorem total_charge (h : Control t L f) {S : ℝ} (hs : 0 < S)
    (ht : 0 < T) {s : Finset ℕ} (cheap : ∀ j ∈ s, (∫ y in block S j, row f y) ≤ T * S) :
    Integrable (fun p => ∑ j ∈ s, charge f (block S j) p) ∧
    (∫ p, ∑ j ∈ s, charge f (block S j) p) ≤ 4 * (T * S) * ∫ p, f p := by
  have hi (j : ℕ) (_ : j ∈ s) : Integrable (charge f (block S j)) :=
    (charge_integral h measurableSet_Ioc).1
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi, ← h.rows.2]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sum_blocks_le hs h.rows.1 h.row_nonneg s) (by positivity : 0 ≤ 4 * (T * S)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [(charge_integral h (show MeasurableSet (block S j) from measurableSet_Ioc)).2,
    sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (cheap j hj) (integral_nonneg h.row_nonneg)) (by norm_num)

/-- On selected blocks, the contribution of tilts larger than twice the
row budget is bounded by the total cost times the budget of one block. -/
theorem weighted_tail (h : Control t L f) (hl : 0 ≤ L) (c : Covers t (rect L L))
    {m : ℕ} (hs : 0 < (m : ℝ)) (ht : 0 < T) {s : Finset ℕ}
    (cheap : ∀ j ∈ s, (∫ y in block m j, row f y) ≤ T * m) :
    (∫ p in rect L L, meshTilt t L p ^ 2 * cutoff m s p.2) ≤
      energy t L (2 * T) + 4 * (T * m) * ∫ p, f p := by
  let F (p : Point) := ∑ j ∈ s, charge f (block m j) p
  have nn (p : Point) : 0 ≤ F p := Finset.sum_nonneg fun _ _ => charge_nonneg h _ p
  obtain ⟨hi, bill⟩ := total_charge h hs ht cheap
  have each : ∀ᵐ p : Point, ∀ j : s, p.2 ∈ block m j.val → 2 * T < meshTilt t L p →
      meshTilt t L p ^ 2 ≤ charge f (block m j.val) p :=
    ae_all_iff.mpr fun j => high_tilt h hl c hs (cheap j j.property)
  have cmp : ∀ᵐ p : Point, meshTilt t L p ^ 2 * cutoff m s p.2 ≤
      truncated (2 * T) (meshTilt t L p) + F p := by
    filter_upwards [each] with p hp
    have weight := cutoff_range m s p.2
    have le := mul_le_of_le_one_right (sq_nonneg (meshTilt t L p)) weight.2
    unfold truncated
    split
    · exact le.trans (le_add_of_nonneg_right (nn _))
    next e =>
      rw [zero_add]
      rcases weight.1.eq_or_lt with hz | hz
      · rw [← hz, mul_zero]
        exact nn _
      obtain ⟨j, hj, mem⟩ := cutoff_support hs hz
      exact le.trans ((hp ⟨j, hj⟩ mem (not_le.mp e)).trans (Finset.single_le_sum
        (f := fun k => charge f (block m k) p) (fun _ _ => charge_nonneg h _ _) hj))
  have iw : Integrable (fun p : Point => meshTilt t L p ^ 2 * cutoff m s p.2) :=
    (h.mesh_energy c hl).1.mono' (((measurable_meshTilt t L).pow_const 2).mul
      ((cutoff_lip hs s).continuous.measurable.comp measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (cutoff_range m s _).1)]
        exact mul_le_of_le_one_right (sq_nonneg _) (cutoff_range m s _).2)
  have it := truncated_integrable h hl c (2 * T)
  apply (integral_mono_ae iw.integrableOn (it.add hi).integrableOn (ae_restrict_of_ae cmp)).trans
  simp only [Pi.add_apply]
  rw [integral_add it.integrableOn hi.integrableOn]
  exact add_le_add le_rfl ((setIntegral_le_integral hi (ae_of_all _ nn)).trans bill)

end Rigidity

end SquarePacking.SquareCovering
