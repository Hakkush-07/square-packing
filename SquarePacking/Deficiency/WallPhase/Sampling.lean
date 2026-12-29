module

public import SquarePacking.Deficiency.WallPhase.Lines
public import SquarePacking.Deficiency.LocalEstimates.Restriction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One exclusion before sampling the sections

The width of columns without a fit is estimated only over the selected
heights. The line bound is global and includes the four-unit margin
needed to test an interpolated long profile at each end. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPhase

open WastedSpace.SharpWaste

open Spans

variable {ι : Type} {tile : ι → UnitSquare} {n : ℕ} {L δ e d K H α : ℝ}

/-- All the endpoint data from one sampled line. The exceptional set
of heights is chosen before the target slope or subinterval. -/
structure Column (tile : ι → UnitSquare) (dir : TransportDirection)
    (δ d L K α x : ℝ) (J A : Set ℝ) : Prop where
  board : x ∈ Icc 0 L
  regular : ∃ w, RegularLine (traceLine tile δ (across dir) x) w (K * d) L
  bound : ∀ z, magnitude tile δ (across dir) (x,z) ≤ K * d
  margin : ∀ z i, (disk ((across dir).physical (x,z)) 4 ∩ (tile i).closedTile).Nonempty →
    (tile i).inclination ≤ K * d
  model : ∀ z ∈ J, z ∉ A → ∀ p η : ℝ, 3 * α + η ≤ |p| → |p| + η ≤ K + 1 →
    |traceLine tile δ (across dir) x z / d - p| ≤ η →
    Fit (phaseSection tile dir x) (orient (across dir) p) d z
      ((1 + 12 * Real.pi) * α + 4 * Real.pi * η)

/-- Fix the first width constant before shrinking the fit tolerance.
The second width cost is the area of the bad traces divided by H. -/
theorem sample_lines :
    ∃ B > (0 : ℝ), ∀ {α : ℝ}, 0 < α → α ≤ 1 / 4 → ∃ C > (0 : ℝ),
    ∀ {n : ℕ} {L E e δ : ℝ} (P : Packing (Fin n) L L), 0 ≤ L → P.waste ≤ E →
    0 < e → e ≤ 1 → 1 ≤ E * e → e ≤ δ / 2 → δ ≤ slopeCutoffAngle →
    let tile := P.pinwheelCompletion
    let d := e ^ 2
    ∀ {K H A : ℝ}, 0 < K → 0 < H → 0 ≤ A →
      (K + 1 + α) * d ≤ δ / 2 → (K + 1 + α) ^ 2 * d ≤ α →
      ∀ (dir : TransportDirection) {J : Set ℝ}, MeasurableSet J → J ⊆ Icc 0 L →
      volume J ≤ ENNReal.ofReal A →
      ∃ U : Set ℝ, MeasurableSet U ∧
        volume U ≤ ENNReal.ofReal (B * P.waste / (K * d)) +
          ENNReal.ofReal ((C * E / d ^ 2 + C * E / e * A) / H) ∧
        ∀ x ∈ Icc 0 L, x ∉ U → ∃ X : Set ℝ, MeasurableSet X ∧
          volume X ≤ ENNReal.ofReal H ∧ Column tile dir δ d L K α x J X := by
  obtain ⟨B, pb, restrict⟩ := LocalEstimates.line_restriction
  refine ⟨B, pb, ?_⟩
  intro α pa sa
  obtain ⟨C, pc, test⟩ := models pa sa
  refine ⟨C, pc, ?_⟩
  intro n L E e δ P hl waste pe se large cut hs tile d K H A pk ph na small tiny dir J mj sub width
  have pd : 0 < d := sq_pos_of_pos pe
  have ne := (P.waste_nonneg hl hl).trans waste
  have gap : K * d < δ := by nlinarith [mul_pos pa pd]
  have sh : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  obtain ⟨U, mu, cu, ok⟩ := restrict P hl (mul_pos pk pd) gap sh (across dir)
  obtain ⟨S, ms, area, fit⟩ := test P hl waste pe se large cut hs dir
  let T := S ∩ Prod.snd ⁻¹' J
  have mt : MeasurableSet T := ms.inter (measurable_snd mj)
  let bad := fun x : ℝ => (Prod.mk x) ⁻¹' T
  have size : (∫⁻ x, volume (bad x)) ≤
      ENNReal.ofReal ((C * E / d ^ 2 + C * E / e * A) / H * H) := by
    rw [div_mul_cancel₀ _ ph.ne', ← Measure.prod_apply mt, ← Measure.volume_eq_prod]
    apply (area J mj).trans
    refine (add_le_add le_rfl (mul_le_mul_right width _)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  obtain ⟨V, mv, cv, excellent⟩ := width_markov (measurable_measure_prodMk_left mt) ph size
  refine ⟨U ∪ V, mu.union mv, (measure_union_le ..).trans (add_le_add cu cv), ?_⟩
  intro x hx out
  obtain ⟨reg, line⟩ := ok x (fun h => out (.inl h))
  refine ⟨bad x, (measurable_const.prodMk measurable_id') mt, excellent x (fun h => out (.inr h)),
    hx, reg, fun z => (line z).2.1, fun z => (line z).2.2, ?_⟩
  intro z hz good p η lo hi near
  exact fit (x := x) (z := z) ⟨hx, sub hz⟩ (fun h => good ⟨h, hz⟩)
    small tiny lo hi (line z).1 near

end SquarePacking.Deficiency.WallPhase
