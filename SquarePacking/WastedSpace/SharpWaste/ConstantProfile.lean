module

public import SquarePacking.WastedSpace.SharpWaste.HorizontalTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A unit vertical profile from fixed horizontal flatness

The horizontal test is bounded below before division in (A4). The
flatness tolerance is independent of the actual local waste.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

universe u

theorem first_moment_scale {M α K : ℝ} (hm : 10 ≤ M) (ha : 0 < α)
    (ha' : α ≤ 1 / 4) (hk : 0 ≤ K) : M * K ≤ M ^ 2 * K / α := by
  rw [le_div_iff₀ ha, mul_right_comm, mul_assoc, sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hk) (by linarith)

/-- If a test detects one rotated profile then the other is nearly constant.
The distance and the area estimate use the same constant. -/
theorem exists_model_profile :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {ι : Type u} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ (z : Point) {M e α : ℝ}, 10 ≤ M → 0 < e → e ≤ 1 → 0 < α → α ≤ 1 / 4 →
      boxWaste tile z (100 * M / e) ≤ η * α →
      ∀ i, z ∈ (tile i).closedTile → (tile i).inclination ≤ Real.pi / 16 →
      let frame := profileFrame tile z M e
      ∀ d d' : TransportDirection, d ≠ d' →
      (∀ {B : ℝ → ℝ}, VariationBound (rotatedPhase tile frame d') (3 * M / e) B →
        e * (∫ x in spanI (3 * M / e), B x) ≤ α * M / 2 →
        ∃ a, DiagonalTest (3 * M) 1 a ∧
          α * M / 4 ≤ ‖profileTest a (scaledPhase (rotatedPhase tile frame d') e) (3 * M)‖) →
      ∃ c : ℂ, ‖c‖ = 1 ∧
        let F := rotatedPhase tile frame d
        let D := C * M ^ 2 * boxWaste tile z (100 * M / e) / α
        profileDistance (scaledPhase F e) M c ≤ D ∧
        e ^ 2 * (∫ p in box 0 (3 * M / e), ‖F p - c‖) ≤ 6 * M * D := by
  obtain ⟨A, τ, hA, ht, prod⟩ := diagonal_profile_bound.{u}
  obtain ⟨V, ε, hv, hε, var⟩ := exists_profile_variation.{u}
  let η := min τ (min ε (1 / (2 * V)))
  have hp : 0 < η := by unfold η; positivity
  refine ⟨16 * A + 2 * V, η, by positivity, hp, ?_⟩
  intro ι tile hd z M e α hm he he' ha ha' low i hi small frame d d' ne detect
  let K := boxWaste tile z (100 * M / e)
  have hk : 0 ≤ K := boxWaste_nonneg ..
  have hM : 0 < M := by linarith
  have le : K ≤ η := low.trans (mul_le_of_le_one_right hp.le (by linarith))
  have lv : K ≤ ε := le.trans ((min_le_right ..).trans (min_le_left ..))
  have cost : V * M * K ≤ α * M / 2 := by
    have l : η ≤ 1 / (2 * V) := (min_le_right ..).trans (min_le_right ..)
    have ll : 2 * V * η ≤ 1 := (le_div_iff₀' (by positivity)).mp l
    have z₁ := mul_le_mul_of_nonneg_right ll ha.le
    have z₂ := mul_le_mul_of_nonneg_left low hv.le
    have vk : V * K ≤ α / 2 := by unfold K; linarith only [z₁, z₂]
    linarith only [mul_le_mul_of_nonneg_right vk hM.le]
  obtain ⟨B, vb, bi⟩ := var tile hd z hm he he' lv i hi small d'
  obtain ⟨a, ha₀, reg⟩ := detect vb (((le_div_iff₀' he).mp bi).trans cost)
  obtain ⟨D, vd, di⟩ := var tile hd z hm he he' lv i hi small d
  obtain ⟨g, c, hg, hc, dist, area⟩ := vd.scaled_unit_test hM he
    (measurable_rotatedPhase hd frame d) (norm_rotatedPhase tile frame d)
  let T := ‖profileTest g (scaledPhase (rotatedPhase tile frame d) e) (3 * M)‖
  have product := prod tile hd z hm he he' (le.trans (min_le_left ..)) i hi small
  have cmp : T * (α * M / 4) ≤ A * M ^ 3 * K := by
    apply (mul_le_mul_of_nonneg_left reg (norm_nonneg _)).trans
    cases d <;> cases d' <;> first
      | exact (ne rfl).elim
      | exact product g a hg ha₀
      | rw [mul_comm]; exact product a g ha₀ hg
  have test : T ≤ 4 * A * (M ^ 2 * K / α) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < α * M / 4)
    apply cmp.trans_eq
    field_simp
  have vcost : e * (∫ x in spanI (3 * M / e), D x) ≤ V * (M ^ 2 * K / α) := by
    apply ((le_div_iff₀' he).mp di).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (first_moment_scale hm ha ha' hk) hv.le
  have total : 4 * T + 2 * (e * ∫ x in spanI (3 * M / e), D x) ≤
      (16 * A + 2 * V) * M ^ 2 * K / α :=
    (add_le_add (mul_le_mul_of_nonneg_left test (by norm_num : (0 : ℝ) ≤ 4))
      (mul_le_mul_of_nonneg_left vcost (by norm_num : (0 : ℝ) ≤ 2))).trans_eq (by ring)
  refine ⟨c, hc, dist.trans ?_, area.trans (mul_le_mul_of_nonneg_left total (by positivity))⟩
  apply le_trans _ total
  have h : 0 ≤ e * ∫ x in spanI (3 * M / e), D x :=
    mul_nonneg he.le (integral_nonneg (fun x => vd.nonneg x))
  exact add_le_add le_rfl (by linarith)

/-- A quantified constant-profile estimate for the vertical factor. -/
theorem exists_constant_profile :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {ι : Type u} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ (z : Point) {M e α : ℝ}, 10 ≤ M → 0 < e → e ≤ 1 → 0 < α → α ≤ 1 / 4 →
      boxWaste tile z (100 * M / e) ≤ η * α →
      ∀ i, z ∈ (tile i).closedTile → (tile i).inclination ≤ Real.pi / 16 →
      let frame := profileFrame tile z M e
      α * e ≤ |Real.sin frame.angle| →
      ∀ b : ℂ, e ^ 2 * (∫ p in box z (10 * M / e), ‖horizontalCharacter tile p - b‖) ≤ α * M ^ 2 →
      ∃ c : ℂ, ‖c‖ = 1 ∧
        profileDistance (scaledPhase (rotatedPhase tile frame .vertical) e) M c ≤
          C * M ^ 2 * boxWaste tile z (100 * M / e) / α := by
  obtain ⟨C, η, hc, hη, model⟩ := exists_model_profile.{u}
  refine ⟨C, η, hc, hη, ?_⟩
  intro ι tile hd z M e α hm he he' ha ha' low i hi small frame freq b flat
  obtain ⟨c, hc, dist, _⟩ := model tile hd z hm he he' ha ha' low i hi small
    .vertical .horizontal (by intro h; cases h) (fun vb cost =>
      exists_horizontal_test hd frame hm he ha ha' freq b flat vb cost)
  exact ⟨c, hc, dist⟩

end SquarePacking.WastedSpace.SharpWaste
