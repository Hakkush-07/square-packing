module

public import SquarePacking.SquareCovering.Sharp.CommonOverlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A uniform budget and bounded variation for each paid window -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

/-- Choose the contact thresholds before the board, the tilt cap, the
window labels and the profile data. No finiteness of variation is assumed. -/
theorem overlap_budget {ε : ℝ} (he : 0 < ε) :
    ∃ τ ρ η κ : ℝ, Accuracy τ ρ η κ ∧ 0 < κ ∧
      ∀ {α : Type*} [Fintype α] {n : ℕ} {t : Fin n → UnitSquare} {L δ : ℝ},
        Covers t (rect L L) → 0 ≤ L → n = number ⊤ L → 0 < δ → δ ≤ ρ →
        ∀ {Q : α → CoverTube t L δ} {R : α → Work}, Parallel Q → PaidWindows Q R ρ η κ →
          (∑ i, (Q i).total (R i)) ≤ ENNReal.ofReal ((2 + ε) * (n - L ^ 2 : ℝ)) ∧
          ∀ i, BoundedVariationOn ((Q i).value (R i)) (Icc (R i).first (R i).last) := by
  obtain ⟨B,hb,bound⟩ := common_overlap
  let τ := min 1 (ε / (1 + B))
  let ρ := τ / 32
  have pt : 0 < τ := by unfold τ; positivity
  have pr : 0 < ρ := by unfold ρ; positivity
  have C : Accuracy τ ρ (τ * ρ / 384) (τ / 4) :=
    ⟨pt,min_le_left ..,pr,by unfold ρ; linarith,by positivity,by linarith,
      by positivity,by linarith⟩
  refine ⟨_,_,_,_,C,by positivity,?_⟩
  intro α _ n t L δ c hl opt hp small Q R dis ready
  have ne : 0 ≤ (n - L ^ 2 : ℝ) := sub_nonneg.mpr (by simpa [sq] using c.area_le_card hl hl)
  have le : 2 + τ + B * ρ ≤ 2 + ε := by
    have a : τ ≤ ε / (1 + B) := min_le_right ..
    rw [le_div_iff₀ (by positivity)] at a
    unfold ρ
    linarith only [a,mul_pos hb pt]
  have cost := bound c hl opt dis ready hp small C
  refine ⟨cost.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right le ne)),?_⟩
  intro i eq
  obtain ⟨_,_,_,T⟩ := ready i
  have one := (Finset.single_le_sum (f := fun j => (Q j).total (R j))
    (fun _ _ => bot_le) (Finset.mem_univ i)).trans cost
  rw [Tube.total,variation,eq,ENNReal.mul_top (ENNReal.ofReal_pos.mpr T.weight.pos).ne'] at one
  exact ENNReal.ofReal_ne_top (top_unique one)

end SquarePacking.SquareCovering.Sharp
