module

public import SquarePacking.SquareCovering.Sharp.LocalModel
public import SquarePacking.WastedSpace.SharpWaste.ConstantProfile
import Mathlib.Tactic.Linarith
import all SquarePacking.WastedSpace.SharpWaste.DiagonalBound

/-! # A phase detected in one direction forces a constant profile in the other -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {ι : Type*} [Countable ι] {tile : ι → UnitSquare} {frame : UnitSquare}
  {M e α W : ℝ}

def productCost (M W : ℝ) :=
  diagonalCost (3 * M) 1 * (momentBound M W + 3 * W) + 24 * M * variationCost M W

def profileCost (M α W : ℝ) :=
  4 * (productCost M W / (α * M / 4)) + 2 * variationCost M W

theorem ModelEstimates.product (h : ModelEstimates tile frame M e W)
    (hm : 0 < M) (he : 0 < e) :
    let F := fun d => scaledPhase (rotatedPhase tile frame d) e
    ∀ a b, DiagonalTest (3 * M) 1 a → DiagonalTest (3 * M) 1 b →
      ‖profileTest a (F .vertical) (3 * M)‖ * ‖profileTest b (F .horizontal) (3 * M)‖ ≤
        productCost M W := by
  intro F a b ha hb
  let R := 3 * M / e
  have hr : 0 < R := by unfold R; positivity
  have err (d) : (∫ p in box 0 R, profileError (rotatedPhase tile frame d) R p) ≤
      2 * R * (variationCost M W / e) := by
    obtain ⟨v, hv, cost⟩ := h.variation d
    exact (hv.integral_profile hr (unit_rotated ..) (norm_rotatedPhase tile frame d)).trans
      (mul_le_mul_of_nonneg_left ((le_div_iff₀' he).mpr cost) (by positivity))
  have scaled := scaled_profile_cost he (err .horizontal) (err .vertical)
  have aa := ha.scale he (by positivity)
  have bb := hb.scale he (by positivity)
  have diag := h.test aa bb
  rw [show diagonalCost (3 * M / e) e = diagonalCost (3 * M) 1 by
    simp only [diagonalCost, weightBound, mul_assoc (2 : ℝ), div_mul_cancel₀ _ he.ne', mul_one]]
    at diag
  unfold F
  rw [profileTest_scaled he (by positivity), profileTest_scaled he (by positivity)]
  exact (profile_product_le hr aa bb (unit_rotated tile frame .horizontal)
    (unit_rotated tile frame .vertical) (norm_rotatedPhase tile frame _)
    (norm_rotatedPhase tile frame _)).trans (add_le_add diag scaled)

theorem ModelEstimates.constant_profile (h : ModelEstimates tile frame M e W)
    (hm : 0 < M) (he : 0 < e) (ha : 0 < α) (cost : variationCost M W ≤ α * M / 2)
    (d d' : TransportDirection) (ne : d ≠ d')
    (detect : ∀ {B : ℝ → ℝ}, VariationBound (rotatedPhase tile frame d') (3 * M / e) B →
      e * (∫ x in spanI (3 * M / e), B x) ≤ α * M / 2 →
      ∃ a, DiagonalTest (3 * M) 1 a ∧
        α * M / 4 ≤ ‖profileTest a (scaledPhase (rotatedPhase tile frame d') e) (3 * M)‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      let F := rotatedPhase tile frame d
      profileDistance (scaledPhase F e) M c ≤ profileCost M α W ∧
      e ^ 2 * (∫ p in box 0 (3 * M / e), ‖F p - c‖) ≤ 6 * M * profileCost M α W := by
  obtain ⟨B, vb, bi⟩ := h.variation d'
  obtain ⟨a, ha₀, reg⟩ := detect vb (bi.trans cost)
  obtain ⟨D, vd, di⟩ := h.variation d
  obtain ⟨g, c, hg, hc, dist, area⟩ := vd.scaled_unit_test hm he
    (unit_rotated ..) (norm_rotatedPhase tile frame d)
  let T := ‖profileTest g (scaledPhase (rotatedPhase tile frame d) e) (3 * M)‖
  have product := h.product hm he
  have cmp : T * (α * M / 4) ≤ productCost M W := by
    apply (mul_le_mul_of_nonneg_left reg (norm_nonneg _)).trans
    cases d <;> cases d' <;> first
      | exact (ne rfl).elim
      | exact product g a hg ha₀
      | rw [mul_comm]; exact product a g ha₀ hg
  have test : T ≤ productCost M W / (α * M / 4) := (le_div_iff₀ (by positivity)).mpr cmp
  have total : 4 * T + 2 * (e * ∫ x in spanI (3 * M / e), D x) ≤ profileCost M α W :=
    add_le_add (mul_le_mul_of_nonneg_left test (by norm_num))
      (mul_le_mul_of_nonneg_left di (by norm_num))
  refine ⟨c, hc, dist.trans ?_, area.trans (mul_le_mul_of_nonneg_left total (by positivity))⟩
  apply le_trans _ total
  have nh : 0 ≤ e * ∫ x in spanI (3 * M / e), D x :=
    mul_nonneg he.le (integral_nonneg (fun x => vd.nonneg x))
  exact add_le_add le_rfl (by linarith)

end SquarePacking.SquareCovering.Sharp
