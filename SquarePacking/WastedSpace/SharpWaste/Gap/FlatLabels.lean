module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FlightTests
public import SquarePacking.WastedSpace.SharpWaste.Spans.PathFlat
public import SquarePacking.WastedSpace.SharpWaste.LabelBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Flatness on horizontal paths outside a small set of entering labels -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans

/-- Choose the omitted entering labels before applying the local flight
test. Only the section at y has to lie on the board. -/
theorem flat_labels {C M α : ℝ} (pc : 0 < C) (pm : 0 < M) (pa : 0 < α) :
    ∃ B > (0 : ℝ), ∀ᶠ x : ℝ in atTop, ∀ {n : ℕ} {δ s r y : ℝ}
      {P : Packing (Fin n) (x ^ 30) (x ^ 30)}, P.waste ≤ C * x ^ 18 →
      1 / x ^ 2 ≤ δ → δ ≤ slopeCutoffAngle →
      ∀ (G : TransverseFlow (TransportDirection.horizontal.sectionVelocity
        (capVelocity P.pinwheelCompletion δ)) s) {D : ℝ → ℝ},
      EntryBudget P.pinwheelCompletion δ .horizontal G r D →
      ContDiff ℝ 1 (TransportDirection.horizontal.sectionVelocity
        (capVelocity P.pinwheelCompletion δ)) →
      y ∈ Icc 0 (x ^ 30) → y ∈ Icc s r →
      ∃ U : Set ℝ, MeasurableSet U ∧
        volume U ≤ ENNReal.ofReal (B * x ^ 23) + ENNReal.ofReal (∫ z, D z) ∧
        ∀ z : Point, z.1 ∈ Icc 0 (x ^ 30) → G.position y (G.label z.swap) ∈ Icc 0 (x ^ 30) →
          G.label z.swap ∉ U → horizontalFlat P.pinwheelCompletion M (1 / x ^ 6) α z := by
  obtain ⟨B,pb,paths⟩ := path_flat pc pm pa
  refine ⟨B,pb,?_⟩
  filter_upwards [paths] with x good
  intro n δ s r y P waste lo cap G D budget smooth hy pos
  obtain ⟨X,size,flat⟩ := good waste lo cap (d := .horizontal) G y hy
  have mx := measurableSet_toMeasurable volume X
  have cost := entering_width budget smooth pos mx
  rw [measure_toMeasurable] at cost
  refine ⟨G.position y ⁻¹' toMeasurable volume X,
    (G.continuous_position.comp (continuous_const.prodMk continuous_id')).measurable mx,
    cost.trans (add_le_add size le_rfl),?_⟩
  intro z hz atY keep
  have out : G.position y (G.label z.swap) ∉ X := fun h => keep (subset_toMeasurable _ _ h)
  have hit := flat _ atY out z.1 ⟨by linarith [hz.1],by linarith [hz.2]⟩
  rw [move,G.label_position,show G.position z.1 (G.label z.swap) = z.2 from
    G.position_label z.swap] at hit
  exact hit

/-- The label test in HistoryAvailable can enforce horizontal flatness.
Its physical width parameter is a fixed multiple of x¹¹, even though
the tested neighborhood has radius of order x¹². -/
theorem flat_sample {C M α η radius : ℝ} (pc : 0 < C) (pm : 0 < M) (pa : 0 < α)
    (pn : 0 < η) (pr : 0 < radius) :
    ∃ W > (0 : ℝ), ∀ᶠ x : ℝ in atTop, ∀ {n : ℕ} {L δ s r y : ℝ}
      {P : Packing (Fin n) L L}, L = x ^ 30 → P.waste ≤ C * x ^ 18 →
      1 / x ^ 2 ≤ δ → δ ≤ slopeCutoffAngle → s ≤ -1 → L ≤ r → y ∈ Icc 0 L →
      ∀ G : TransverseFlow (TransportDirection.horizontal.sectionVelocity
          (capVelocity P.pinwheelCompletion δ)) s,
      ∃ U : Set ℝ, MeasurableSet U ∧
        ENNReal.ofReal (2 * (2 * (radius * x ^ 12))) * volume U ≤
          ENNReal.ofReal (W * x ^ 11) * ENNReal.ofReal (η * x ^ 24 / 4) ∧
        ∀ z : Point, z.1 ∈ Icc 0 L → G.position y (G.label z.swap) ∈ Icc 0 L →
          G.label z.swap ∉ U → horizontalFlat P.pinwheelCompletion M (1 / x ^ 6) α z := by
  obtain ⟨B,pb,paths⟩ := flat_labels pc pm pa
  obtain ⟨D,pd,entry⟩ := label_budget
  obtain ⟨_,_,flow⟩ := packing_flow
  let W := 16 * radius * (B + D * C) / η
  refine ⟨W,by unfold W; positivity,?_⟩
  filter_upwards [paths,eventually_ge_atTop (1 : ℝ)] with x good hx
  intro n L δ s r y P size waste lo cap start stop hy G
  subst L
  have px := zero_lt_one.trans_le hx
  have hl : 0 ≤ x ^ 30 := by positivity
  have hp := lt_of_lt_of_le (by positivity) lo
  have hs : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at cap; linarith [Real.pi_pos]
  have smooth := (flow _ (P.pinwheelCompletion_disjoint hl hl) hp hs .horizontal).1
  obtain ⟨cost,budget,mass⟩ := entry P hl hp cap .horizontal G start (hl.trans stop)
  have board : y ∈ Icc s r := ⟨by linarith [hy.1],hy.2.trans stop⟩
  obtain ⟨U,mu,bound,flat⟩ := good waste lo cap G budget smooth hy board
  refine ⟨U,mu,?_,flat⟩
  have ne : 0 ≤ ∫ z, cost z := integral_nonneg budget.nonneg
  have total : volume U ≤ ENNReal.ofReal ((B + D * C) * x ^ 23) := by
    apply bound.trans
    rw [← ENNReal.ofReal_add (by positivity) ne,add_mul]
    apply ENNReal.ofReal_le_ofReal
    apply add_le_add le_rfl
    apply mass.trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (waste.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide : 18 ≤ 23)) pc.le)) pd.le
  apply (mul_le_mul_right total _).trans_eq
  have pw : 0 < W := by unfold W; positivity
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold W
  field_simp
  ring

end SquarePacking.WastedSpace.SharpWaste.Gap
