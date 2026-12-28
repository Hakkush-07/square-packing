module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ReservedSlabs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common waste estimate after removing local payments
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}

def reserve (Q : Tube tile δ) (R : Work) (ν : Measure ℝ) (A : Set Point) :=
  ENNReal.ofReal Q.M * Q.withEnds R ν (covered Q R A)

/-- The common waste estimate for the original profiles with A set aside.
Each normal pays only on the enlargement of its own region.
The coefficient of the remaining waste is the original one. -/
theorem reserved_charge :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
    ∀ {α : Type*} [Fintype α] {n : ℕ} {L δ ρ η κ τ D : ℝ}
      (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {Q : α → Tube P.pinwheelCompletion δ} {R : α → Work}, Parallel Q →
      (∀ i, ∃ B H, (Q i).Ready (R i) ρ η κ B H) →
      0 < δ → δ ≤ Real.pi / 8 → 2 * δ ≤ 1 → Accuracy τ ρ η κ →
      (∀ i, ∀ t ∈ Icc (R i).first (R i).last, (Q i).width t ≤ D) →
      ∀ (ν : α → Measure ℝ), (∀ i, TimeMeasure ((Q i).value (R i)) (R i).first (R i).last (ν i)) →
      ∀ A : Set Point, MeasurableSet A → A ⊆ (⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ →
      ∀ U, GapCover P.pinwheelCompletion η A U →
      (∑ i, (Q i).total (R i)) ≤
        ENNReal.ofReal ((2 + τ) * (P.waste - (volume A).toReal)) +
        ENNReal.ofReal (Charging.excess a b c ρ η δ * P.waste) +
        2 * ∑ i, reserve (Q i) (R i) (ν i) (Metric.cthickening (D + 3) (U (Q i).d)) := by
  obtain ⟨a,b,c,ha,hb,hc,price⟩ := smooth_price
  refine ⟨a,b,c,ha,hb,hc,?_⟩
  intro α _ n L δ ρ η κ τ D P hl Q R dis ready hp hs slow acc width ν law A ma empty U cover
  have hd := P.pinwheelCompletion_disjoint hl hl
  have fin := (P.volume_pinwheelCompletion_uncovered hl).trans_ne ENNReal.ofReal_ne_top
  obtain ⟨_,bd⟩ := dis.bound (R := R)
  obtain ⟨G,vis⟩ := visible_family hd (dis.windows R) bd ρ η
  obtain ⟨H,full,_,_,_,use,miss⟩ := restrict_by_normal G cover vis
  let loss := localLoss a b c ρ η δ
  have nc : 0 ≤ loss := localLoss_nn ha.le hb.le hc.le acc.split acc.trim hp
  let S := surviving dis R η U
  have est (i : α) : (Q i).total (R i) ≤ (∑ t ∈ S i, (Q i).slabValue t) +
      ENNReal.ofReal (∫ p, (Q i).share (H.price δ loss) p) +
      2 * reserve (Q i) (R i) (ν i) (Metric.cthickening (D + 3) (U (Q i).d)) := by
    obtain ⟨B,H',r⟩ := ready i
    apply window_charge (A := U (Q i).d) r acc hd hp hs slow (dis.region i) rfl
      (width i) (law i) (S i)
      (fun _ h => (mem_surviving.mp h).1) _ _ (H.integral_price fin _ _ _).1
      (H.price_nn _ nc _) (fun h => price acc hd hp hs full ⟨h.site,h.tilt,h.extreme⟩)
    intro t ht ht'
    exact Classical.byContradiction fun hn => ht' (mem_surviving.mpr ⟨ht,hn⟩)
  apply (Finset.sum_le_sum fun i _ => est i).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  apply add_le_add _ le_rfl
  apply (add_le_add le_rfl (smooth_charges P hl dis H nc)).trans
  have nj : 0 ≤ H.jumps δ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ep : 0 ≤ 2 * loss * (diskArea 10).toReal * P.waste :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) nc) ENNReal.toReal_nonneg)
      (P.waste_nonneg hl hl)
  rw [ENNReal.ofReal_add nj ep,← add_assoc]
  exact add_le_add
    (reserved_slabs hl dis ready hp hs acc H use full.long ma empty cover miss) le_rfl

end SquarePacking.WastedSpace.SharpWaste.Gap
