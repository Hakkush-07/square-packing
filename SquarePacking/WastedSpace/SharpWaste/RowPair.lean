module

public import SquarePacking.WastedSpace.SharpWaste.Marginals
public import SquarePacking.WastedSpace.SharpWaste.TubeVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A comparison for two rows of the packing

The witnesses to transport need only exist for each pair separately.
Their cost is in angle units. No change of coordinates in the pair
measure, or measurability of the choice of good labels, is needed.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {ι : Type*} {tile : ι → UnitSquare}

/-- Data needed on the slab joining p to z. The physical trace at z is
used on the image of the good subset of the first interval. -/
def RowTransport (tile : ι → UnitSquare) (p z : Point) (M e T D : ℝ) : Prop :=
  ∃ (v : Point → ℝ) (F : TransverseFlow v p.2) (G : Set ℝ)
      (q R : ℝ → ℝ) (a Q : ℝ),
    ContDiff ℝ 1 v ∧ MeasurableSet G ∧ G ⊆ rowSpan p.1 (1 / e) ∧
    1 / e ≤ volume.real G ∧ F.position z.2 '' G ⊆ rowSpan z.1 (M / e) ∧
    (∀ y ∈ G, 1 / 2 ≤ F.jacobian z.2 y) ∧ IntegrableOn R G ∧
    (∀ y ∈ G, pathResidual (rowCharacter tile p.2) (rowCharacter tile z.2)
      (F.position z.2) q y + 2 * Real.pi *
      (|q y - Q| + 2 * T * e * |F.position z.2 y - y - a|) ≤ R y) ∧
    e ^ 2 * (∫ y in G, R y) ≤ D

private theorem pair_scale {s u T e K A B C X Y Z : ℝ}
    (he : 0 < e) (hk : 4 ≤ K) (ht : 32 * T ≤ K)
    (hs : |s| ≤ 2 * T * e) (hu : |u| ≤ 2 * T * e)
    (a : e ^ 2 * X ≤ A) (b : e ^ 2 * Y ≤ B) (c : e ^ 2 * Z ≤ C)
    (test : ∀ d, 0 < d → d ≤ 1 / e / 4 → 2 * d * |s - u| ≤ 1 / 4 →
      1 / e * d * |s - u| ≤ 3 * (X + (2 * Y + Z))) :
    |s - u| ≤ 3 * K * (A + 2 * B + C) := by
  have pos : 0 < K := by linarith
  have hd : 1 / (K * e) ≤ 1 / e / 4 := by
    rw [div_div, mul_comm e]
    gcongr
  have band : 2 * (1 / (K * e)) * |s - u| ≤ 1 / 4 := by
    field_simp
    linarith [abs_sub s u, mul_le_mul_of_nonneg_right ht he.le]
  have step := test _ (by positivity) hd band
  field_simp at step
  apply step.trans
  linarith only [mul_le_mul_of_nonneg_left a pos.le, mul_le_mul_of_nonneg_left b pos.le,
    mul_le_mul_of_nonneg_left c pos.le]

theorem row_pair (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    {p z : Point} {M e T K g h A B C : ℝ}
    (hm : 1 ≤ M) (he : 0 < e) (hk : 4 ≤ K) (ht : 32 * T ≤ K)
    (tr₁ : RowTrace tile p M e T g A) (tr₂ : RowTrace tile z M e T h B)
    (bridge : RowTransport tile p z M e T C) :
    |g - h| ≤ A + B + 6 * K * (A + 2 * B + C) := by
  obtain ⟨α, c, hc, ha, hs, eg, first⟩ := tr₁
  obtain ⟨β, b, hb, hb', hu, eh, second⟩ := tr₂
  obtain ⟨v, F, G, q, R, a, Q, hv, mg, sub, size, img, jac, ir, cost, cr⟩ := bridge
  have le := div_le_div_of_nonneg_right hm he.le
  have start := first G (sub.trans (Icc_subset_Icc (by linarith) (by linarith)))
  have cmp : |Real.sin α - Real.sin β| ≤ 3 * K * (A + 2 * B + C) := by
    apply pair_scale he hk ht hs hu start (second _ img) cr
    intro d pd sd band
    have sub' : G ⊆ Icc (p.1 - 1 / e) (p.1 - 1 / e + 2 * (1 / e)) := by
      rw [show p.1 - 1 / e + 2 * (1 / e) = p.1 + 1 / e by ring]
      exact sub
    refine pair_transport F hv _ pd sd band mg sub' size
      ((measure_mono img).trans_lt measure_Icc_lt_top).ne jac
      (measurable_rowCharacter hd _) (norm_rowCharacter _ _)
      (measurable_rowCharacter hd _) (norm_rowCharacter _ _) hc hb q a Q ir ?_
    intro y hy
    apply le_trans _ (cost y hy)
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (abs_add_le ..).trans
    rw [abs_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
  have gap := (abs_abs_sub_abs_le_abs_sub α β).trans ((angle_from_sine ha hb').trans
    (mul_le_mul_of_nonneg_left cmp (by norm_num)))
  rw [abs_sub_comm] at eh
  linarith only [abs_sub_le g |α| h, abs_sub_le |α| |β| h, eg, eh, gap]

end SquarePacking.WastedSpace.SharpWaste
