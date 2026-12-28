module

public import SquarePacking.Geometry.LocalOrientation
import Mathlib.Tactic.Linarith

/-! # Ordinary covers and finite fractional packings

Closed tiles must fit strictly inside the board. A cover can charge grid lines
and points. Every fractional packing respects capacity there too.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Covering

def board (L : ℝ) : Set Point := Ioo 0 L ×ˢ Ioo 0 L

theorem board_measurable (L : ℝ) : MeasurableSet (board L) :=
  measurableSet_Ioo.prod measurableSet_Ioo

/-- Orientations use the repository's quarter-turn convention. -/
def tests (L : ℝ) (Θ : Set Real.Angle) : Set UnitSquare :=
  {q | q.closedTile ⊆ board L ∧ orientation q.angle ∈ Θ}

variable {L : ℝ} {Θ : Set Real.Angle}

/-- Only mass on the board is charged. All constraints are on closed tiles. -/
def Covers (L : ℝ) (Θ : Set Real.Angle) (μ : Measure Point) : Prop :=
  ∀ q ∈ tests L Θ, 1 ≤ μ.real q.closedTile

def costs (L : ℝ) (Θ : Set Real.Angle) : Set ℝ :=
  {c | ∃ μ : Measure Point, IsFiniteMeasure μ ∧ Covers L Θ μ ∧ μ.real (board L) = c}

def budget (L : ℝ) (Θ : Set Real.Angle) : ℝ := sInf (costs L Θ)

def saving (L : ℝ) (Θ : Set Real.Angle) : ℝ := L ^ 2 - budget L Θ

/-- The index type may be empty. Repeated placements are allowed. -/
def Fractional {ι : Type} [Fintype ι] (tile : ι → UnitSquare) (a : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ a i) ∧ ∀ x : Point,
    ∑ i, (tile i).closedTile.indicator (fun _ => a i) x ≤ 1

def weights (L : ℝ) (Θ : Set Real.Angle) : Set ℝ :=
  {b | ∃ (ι : Type) (_ : Fintype ι) (tile : ι → UnitSquare) (a : ι → ℝ),
    (∀ i, tile i ∈ tests L Θ) ∧ Fractional tile a ∧ ∑ i, a i = b}

def capacity (L : ℝ) (Θ : Set Real.Angle) : ℝ := sSup (weights L Θ)

theorem zero_mem_weights (L : ℝ) (Θ : Set Real.Angle) : 0 ∈ weights L Θ :=
  ⟨Fin 0, inferInstance, Fin.elim0, Fin.elim0, by simp,
    ⟨by simp, by simp⟩, by simp⟩

theorem costs_bddBelow (L : ℝ) (Θ : Set Real.Angle) : BddBelow (costs L Θ) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨μ, _, _, rfl⟩
  exact measureReal_nonneg

theorem budget_le {μ : Measure Point} [IsFiniteMeasure μ] (h : Covers L Θ μ) :
    budget L Θ ≤ μ.real (board L) :=
  csInf_le (costs_bddBelow L Θ) ⟨μ, inferInstance, h, rfl⟩

theorem area_mem_costs (hL : 0 ≤ L) (Θ : Set Real.Angle) : L ^ 2 ∈ costs L Θ := by
  have vol : volume (board L) = ENNReal.ofReal (L ^ 2) := by
    rw [board, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
      sub_zero, sq, ENNReal.ofReal_mul hL]
  refine ⟨volume.restrict (board L), ⟨by rw [Measure.restrict_apply_univ, vol]; finiteness⟩,
    ?_, ?_⟩
  · intro q hq
    rw [measureReal_restrict_apply q.isClosed_closedTile.measurableSet,
      inter_eq_self_of_subset_left hq.1, measureReal_def, q.volume_closedTile, ENNReal.toReal_one]
  · rw [measureReal_restrict_apply (board_measurable L), inter_self, measureReal_def, vol,
      ENNReal.toReal_ofReal (sq_nonneg _)]

theorem saving_nonneg (hL : 0 ≤ L) (Θ : Set Real.Angle) : 0 ≤ saving L Θ :=
  sub_nonneg.mpr (csInf_le (costs_bddBelow L Θ) (area_mem_costs hL Θ))

theorem weight_le_cost {a c : ℝ} (ha : a ∈ weights L Θ) (hc : c ∈ costs L Θ) : a ≤ c := by
  obtain ⟨ι, inst, tile, w, ht, ⟨hw, hcap⟩, rfl⟩ := ha
  obtain ⟨μ, fin, cover, rfl⟩ := hc
  let f (i : ι) := (tile i).closedTile.indicator (fun _ => w i)
  have hi (i : ι) : Integrable (f i) (μ.restrict (board L)) :=
    (integrable_const _).indicator (tile i).isClosed_closedTile.measurableSet
  calc
    _ ≤ ∑ i, ∫ x in board L, f i x ∂μ := by
      apply Finset.sum_le_sum
      intro i _
      unfold f
      rw [integral_indicator_const _ (tile i).isClosed_closedTile.measurableSet,
        measureReal_restrict_apply (tile i).isClosed_closedTile.measurableSet,
        inter_eq_self_of_subset_left (ht i).1, smul_eq_mul]
      exact le_mul_of_one_le_left (hw i) (cover _ (ht i))
    _ = ∫ x in board L, ∑ i, f i x ∂μ := (integral_finsetSum _ fun i _ => hi i).symm
    _ ≤ ∫ _ in board L, (1 : ℝ) ∂μ :=
      integral_mono (integrable_finsetSum _ fun i _ => hi i) (integrable_const _) hcap
    _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_one]

theorem weights_bddAbove (hL : 0 ≤ L) (Θ : Set Real.Angle) : BddAbove (weights L Θ) :=
  ⟨L ^ 2, fun _ ha => weight_le_cost ha (area_mem_costs hL Θ)⟩

theorem weak_duality (hL : 0 ≤ L) (Θ : Set Real.Angle) : capacity L Θ ≤ budget L Θ :=
  csSup_le ⟨0, zero_mem_weights L Θ⟩ fun _ ha =>
    le_csInf ⟨_, area_mem_costs hL Θ⟩ fun _ hc => weight_le_cost ha hc

end SquarePacking.Covering
