module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Floor
public import SquarePacking.WastedSpace.SharpWaste.Interpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Total variation on a complete split slab

Interpolate before applying the floor. The clipped profile is
monotone on the slab in either order of the endpoint values.
Any subsequent contraction can only reduce its variation.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

theorem variation_mono {f g : ℝ → ℝ} (S : Set ℝ)
    (step : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ |g x - g y|) :
    eVariationOn f S ≤ eVariationOn g S := by
  refine iSup_le ?_
  rintro ⟨n, u, hu, hm⟩
  refine le_trans ?_ (eVariationOn.sum_le (n := n) hu hm)
  apply Finset.sum_le_sum
  intro i _
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (step _ (hm _) _ (hm _))

private theorem monotone_bound {f : ℝ → ℝ} (hf : Monotone f) {a b : ℝ} (ab : a ≤ b) :
    eVariationOn f (Icc a b) ≤ ENNReal.ofReal |f b - f a| := by
  have h := (hf.monotoneOn (Icc a b)).eVariationOn_eq (left_mem_Icc.mpr ab)
    (right_mem_Icc.mpr ab)
  rw [inter_self] at h
  exact h.trans_le (ENNReal.ofReal_le_ofReal (le_abs_self _))

theorem interpolation_variation (P : ℝ → ℝ) (c : ℝ) {l r : ℝ} (lr : l < r) :
    eVariationOn (fun t => cut c (interpolate P l r t)) (Icc l r) ≤
      ENNReal.ofReal |cut c (P r) - cut c (P l)| := by
  let f := fun t => cut c (interpolate P l r t)
  have left : f l = cut c (P l) := by simp [f, interpolate]
  have right : f r = cut c (P r) := by
    simp [f, interpolate, div_self (sub_ne_zero.mpr lr.ne')]
  have formula (t) : interpolate P l r t = P l + (t - l) / (r - l) * (P r - P l) := by
    unfold interpolate
    ring
  rw [← left, ← right]
  rcases le_total (P l) (P r) with h | h
  · have mono : Monotone f := by
      intro x y xy
      apply cut_mono
      rw [formula, formula]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr lr.le)) (sub_nonneg.mpr h))
    exact monotone_bound mono lr.le
  have mono : Monotone (fun t => -f t) := by
    intro x y xy
    apply neg_le_neg
    apply cut_mono
    rw [formula, formula]
    exact add_le_add le_rfl (mul_le_mul_of_nonpos_right
      (div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr lr.le)) (sub_nonpos.mpr h))
  have step (x) (_ : x ∈ Icc l r) (y) (_ : y ∈ Icc l r) :
      |f x - f y| ≤ |-f x - -f y| := by rw [neg_sub_neg, abs_sub_comm]
  exact (variation_mono _ (g := fun t => -f t) step).trans
    ((monotone_bound mono lr.le).trans_eq (by rw [neg_sub_neg, abs_sub_comm]))

/-- The charge uses the raw values P from before interpolation and
the unnormalized floor c. The scaling by the weight mass m is exact. -/
theorem slab_variation {ρ m c l r F δ ε κ : ℝ} {P : ℝ → ℝ}
    (lr : l < r) (pm : 0 < m) (hc : 0 ≤ c)
    (contact : SlabEstimate ρ c (m * P l) (m * P r) F δ ε)
    (nk : 0 ≤ κ) (sk : κ ≤ 2) (small : 4 * ε + 2 * δ ≤ κ * (ρ * c / 4))
    (φ : ℝ → ℝ) (contract : ∀ x y, |φ x - φ y| ≤ |x - y|) :
    ENNReal.ofReal m *
      eVariationOn (fun t => φ (cut (c / m) (interpolate P l r t))) (Icc l r) ≤
        ENNReal.ofReal ((2 + κ) * F) := by
  have h := (variation_mono _ (fun _ _ _ _ => contract _ _)).trans
    (interpolation_variation P (c / m) lr)
  apply (mul_le_mul_right h (ENNReal.ofReal m)).trans
  rw [← ENNReal.ofReal_mul pm.le]
  apply ENNReal.ofReal_le_ofReal
  rw [← abs_of_pos pm, ← abs_mul, abs_of_pos pm, mul_sub, mul_cut pm, mul_cut pm]
  exact contact.charge hc nk sk small

end SquarePacking.WastedSpace.SharpWaste.Charging
