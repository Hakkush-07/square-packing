module

public import SquarePacking.Deficiency.MovingWindows.Gaps
public import SquarePacking.WastedSpace.SharpWaste.Charging.Trims
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common area bound for profiles with variable reference

Assign each window its share of one waste bound. The reference
variation is separate so a window multiplier can be applied to it
later, without subtracting potentially infinite variations. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.MovingWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

theorem cutoff {τ ρ η κ δ : ℝ} (acc : Accuracy τ ρ η κ) (small : δ ≤ ρ * η) :
    δ ≤ Real.pi / 8 := by
  have h := small.trans (mul_le_of_le_one_right acc.split.le
    (show η ≤ 1 by linarith [acc.bounds.1, acc.narrow, acc.small]))
  linarith [acc.small, acc.narrow, Real.pi_gt_three]

/-- The accuracy parameters work for all packings, both directions,
and every finite family of windows and references at once. -/
theorem common {ε : ℝ} (pe : 0 < ε) :
    ∃ τ ρ η κ : ℝ, Accuracy τ ρ η κ ∧ 0 < κ ∧
    ∀ {α : Type*} [Fintype α] {n : ℕ} {L δ : ℝ}
      (P : Packing (Fin n) L L), 0 ≤ L → 0 < δ → δ ≤ ρ * η →
      ∀ {Q : α → Tube P.pinwheelCompletion δ} {R : α → Work} {B : α → ℝ},
        Parallel Q → (∀ i, Selected (Q i) (R i) ρ η (B i)) →
        ∀ s : α → ℝ → ℝ, (∀ i, Fits (Q i) (R i) ρ κ (B i) (s i)) →
        ∃ pay : α → ℝ≥0∞, (∑ i, pay i) ≤ ENNReal.ofReal ((2 + ε) * P.waste) ∧
          ∀ i, total (Q i) (R i) (s i) ≤ pay i + reference (Q i) (R i) (s i) := by
  obtain ⟨A, M, J, ha, hm, hj, price⟩ := smooth_price
  obtain ⟨τ, ρ, η, κ, acc, pk, err⟩ := choose_trims ha hm hj pe
  refine ⟨τ, ρ, η, κ, acc, pk, ?_⟩
  intro α _ n L δ P hl hp small Q R B dis chosen s fits
  have hs := cutoff acc small
  have hd := P.pinwheelCompletion_disjoint hl hl
  have fin := (P.volume_pinwheelCompletion_uncovered hl).trans_ne ENNReal.ofReal_ne_top
  obtain ⟨_, bd⟩ := dis.bound (R := R)
  obtain ⟨G, full⟩ := visible_family hd (dis.windows R) bd ρ η
  let c := localLoss A M J ρ η δ
  have nc : 0 ≤ c := localLoss_nn ha.le hm.le hj.le acc.split acc.trim hp
  refine ⟨fun i => slabSum (Q i) (R i) (s i) +
    ENNReal.ofReal (∫ p, (Q i).share (G.price δ c) p), ?_, ?_⟩
  swap
  · intro i
    rw [add_assoc]
    exact (chosen i).bound hd hp hs acc.split (dis.region i) rfl _ _
      (G.integral_price fin _ _ _).1 (G.price_nn _ nc _) (price acc hd hp hs full)
  rw [Finset.sum_add_distrib]
  apply (add_le_add le_rfl (smooth_charges P hl dis G nc)).trans
  have nj : 0 ≤ G.jumps δ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have nw := P.waste_nonneg hl hl
  have ep : 0 ≤ 2 * c * (diskArea 10).toReal * P.waste :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two nc) ENNReal.toReal_nonneg) nw
  rw [ENNReal.ofReal_add nj ep, ← add_assoc]
  apply (add_le_add (slab_bound P hl dis chosen fits hp hs acc full) le_rfl).trans
  rw [← ENNReal.ofReal_add (mul_nonneg (by linarith [acc.pos]) nw) ep,
    ← add_mul, add_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (err δ small)) nw)

end SquarePacking.Deficiency.MovingWindows
