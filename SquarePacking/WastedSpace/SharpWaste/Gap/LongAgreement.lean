module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Long
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Binary agreement on the retained long tubes
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans ThreeAngles

/-- One set of bad physical points works for every kept long strip
and every sufficiently low threshold μ. A separately controlled set
of entire entering cells can fail the floor condition. -/
theorem long_agreement :
    ∃ C Y V : ℝ, 0 < C ∧ 0 < Y ∧ 0 < V ∧
    ∀ {n : ℕ} {L δ : ℝ} (P : Packing (Fin n) L L), 0 ≤ L → 0 < δ → δ ≤ Real.pi / 8 →
    ∀ {d : TransportDirection} {s r W M e α β K J A ρ ξ D h γ : ℝ}
      {F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s}
      {S : Finset ℤ} {Q : ↥S → Tube P.pinwheelCompletion δ} {R : ↥S → Work} {η κ : ℝ},
    LongGrid F r W M e α β K J A ρ ξ D h γ S Q → 0 < W → γ ≤ 1 / 10 → β ≤ W / 4 →
    0 < K → 0 < D → (D + Y) * β < δ →
    (∀ i, ∃ B H, (Q i).Ready (R i) ρ η κ B H) →
    ∀ {p t b : ℝ}, SingleHigh P.pinwheelCompletion δ t p → 0 < b → 2 * b < p →
    t ≤ b / 4 →
    ∃ X : Set Point, MeasurableSet X ∧ ENNReal.ofReal (b / 4) * volume X ≤
      ENNReal.ofReal ((6 * W + 3) * C * ((diskArea 200).toReal * P.waste)) +
      ENNReal.ofReal (V * ((diskArea 200).toReal * P.waste)) ∧
    ∀ z ∉ X, ∀ i, z.2 ∈ Icc (R i).first (R i).last → z.1 ∈ strip (Q i) z.2 →
      (Q i).floor / (Q i).M ≤ b / 4 → ∀ μ : ℝ, 0 ≤ μ → μ ≤ b / 4 →
      ∀ u, d.physical z ∈ (P.pinwheelCompletion u).closedTile →
      truncate p b (cut μ ((Q i).clipped (R i) z.2)) =
        if (P.pinwheelCompletion u).inclination = p then 1 else 0 := by
  obtain ⟨C,Y,pc,py,transfer⟩ := long_transfer
  obtain ⟨V,pv,near⟩ := exists_capField_error
  refine ⟨C,Y,V,pc,py,pv,?_⟩
  intro n L δ P hl hp hs d s r W M e α β K J A ρ ξ D h γ F S Q R η κ grid pw sg small pk pd
    thin ready p t b types pb sep low
  obtain ⟨E,me,ce,err⟩ := transfer P hl hp hs grid pw sg small pk pd thin ready
  let w := fun z => V * wasteAt P.pinwheelCompletion (d.physical z)
  let g := fun z => E z + ENNReal.ofReal (w z)
  let X := {z | ENNReal.ofReal (b / 4) ≤ g z}
  have mw : Measurable w := measurable_const.mul
    ((measurable_wasteAt _).comp d.physical.continuous.measurable)
  have mx : MeasurableSet X := measurableSet_le measurable_const (me.add mw.ennreal_ofReal)
  refine ⟨X,mx,?_,?_⟩
  · rw [← setLIntegral_const]
    apply (setLIntegral_mono' (g := g) mx (fun _ hz => hz)).trans
    apply (setLIntegral_le_lintegral X g).trans
    unfold g
    rw [lintegral_add_left me]
    exact add_le_add ce (ThreeAngles.area_error P hl pv d)
  intro z out i ht hx floor μ nm sm u mem
  let θ := (P.pinwheelCompletion u).inclination
  let a := magnitude P.pinwheelCompletion δ d z
  have cap : θ ≤ δ := (types.2.2 u).elim (fun h => (h.trans types.2.1).trans types.1)
    (fun h => h.trans_le types.1)
  have er := (abs_norm_sub_norm_le _ _).trans
    (near _ (P.pinwheelCompletion_disjoint hl hl) hp hs u _ mem)
  rw [norm_capVector hp hs,min_eq_left cap] at er
  have h : E z + ENNReal.ofReal (w z) < ENNReal.ofReal (b / 4) := lt_of_not_ge out
  have le : |a - θ| ≤ b / 4 := er.trans ((ENNReal.ofReal_le_ofReal_iff (by positivity :
    0 ≤ b / 4)).mp (le_trans (le_add_left le_rfl) h.le))
  have fit : |a - uncut (Q i) (R i) z.2| ≤ b / 4 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ b / 4)).mp
      ((err z i ht hx).trans (le_trans (le_add_right le_rfl) h.le))
  change truncate p b (max (max (uncut (Q i) (R i) z.2 - (Q i).floor / (Q i).M) 0 - μ) 0) =
    if θ = p then 1 else 0
  split
  next hi =>
    apply truncate_high sep
    apply le_max_of_le_left
    apply le_sub_iff_add_le.mpr
    exact le_max_of_le_left (by linarith [abs_le.mp fit,abs_le.mp le])
  next hi =>
    have basic := (grid.tube i).scaled.toBasic
    have fnn := div_nonneg basic.floor basic.weight.pos.le
    apply truncate_low sep
    rw [max_le_iff,sub_le_iff_le_add,max_le_iff]
    have tiny : θ ≤ t := (types.2.2 u).resolve_right hi
    exact ⟨⟨by linarith [abs_le.mp fit,abs_le.mp le],by linarith⟩,by linarith⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
