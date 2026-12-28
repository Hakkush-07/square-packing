module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FlatLabels
public import SquarePacking.WastedSpace.SharpWaste.Gap.Occupied
public import SquarePacking.WastedSpace.SharpWaste.Gap.RunBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reading the four fields on the flat horizontal paths -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work}
    {p q S σ η : ℝ}

namespace TraceGrid

/-- The same labels certify flatness and both pairs of readings, before
a mesh or any particular family of columns has been selected. -/
def Readings (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z) (R : Index f → Work)
    (p q σ y M₀ e₀ α₀ : ℝ) (U : Set ℝ) :=
  ∃ X : Set Point, MeasurableSet X ∧ volume X ≤ ENNReal.ofReal (σ * x ^ 36) ∧
    ∀ z : Point, z.1 ∈ Icc 0 L →
      (f false).flow.position y ((f false).flow.label z.swap) ∈ Icc 0 L →
      (f false).flow.label z.swap ∉ U →
      horizontalFlat P.pinwheelCompletion M₀ e₀ α₀ z ∧
      (z ∉ X → high P .vertical p z = 1 →
        Agreement f R false p (q * (1 / x ^ 6)) (1 / x ^ 7) z.swap p)

/-- The leaf exception and the flatness exception share a single label
test. The term of order x²⁴ is paid by choosing σ after the width ω. -/
theorem readings_sample {C M₀ α₀ η radius ω : ℝ} (pc : 0 < C) (pm : 0 < M₀)
    (pa : 0 < α₀) (pn : 0 < η) (pr : 0 < radius) (po : 0 < ω) :
    ∀ᶠ x : ℝ in atTop, ∀ {n : ℕ} {L s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
      {P : Packing (Fin n) L L} {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
      {R : Index f → Work} {p q S σ η' y : ℝ},
      L = x ^ 30 → P.waste ≤ C * x ^ 18 → 1 / x ^ 2 ≤ δ → δ ≤ slopeCutoffAngle →
      0 < p → 0 ≤ σ → 32 * radius * σ ≤ ω * η → y ∈ Icc 0 L →
      RunBudget f R p q S σ η' →
      ∃ U : Set ℝ, MeasurableSet U ∧
        ENNReal.ofReal (2 * (2 * (radius * x ^ 12))) * volume U ≤
          ENNReal.ofReal (ω * x ^ 12) * ENNReal.ofReal (η * x ^ 24 / 4) ∧
        Readings f R p q σ y M₀ (1 / x ^ 6) α₀ U := by
  obtain ⟨B,pb,paths⟩ := flat_labels pc pm pa
  obtain ⟨D',pd,entry⟩ := label_budget
  obtain ⟨_,_,flow⟩ := packing_flow
  filter_upwards [paths,eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (32 * radius * (B + 2 * D' * C) / (ω * η))] with x good hx big
  intro n L s r δ M α N k K J A ρ ξ D h γ Z P f R p q S σ η' y size waste lo cap pp ns fee hy run
  subst L
  have px := zero_lt_one.trans_le hx
  have hl : 0 ≤ x ^ 30 := by positivity
  have hp := lt_of_lt_of_le (by positivity) lo
  have hs : δ ≤ π / 8 := by unfold slopeCutoffAngle at cap; linarith [pi_pos]
  let G := (f false).flow
  have smooth := (flow _ (P.pinwheelCompletion_disjoint hl hl) hp hs .horizontal).1
  obtain ⟨cost,budget,mass⟩ := entry P hl hp cap .horizontal (r := r) G
    (by linarith [run.1]) (by linarith [run.2.1])
  have board : y ∈ Icc s r := ⟨by linarith [hy.1,run.1],by linarith [hy.2,run.2.1]⟩
  obtain ⟨U,mu,bound,flat⟩ := good waste lo cap G budget smooth hy board
  obtain ⟨X,mx,cx,leaf⟩ := run.2.2.2.2.2.1 false
  obtain ⟨V,mv,cv,read⟩ := leaf y hy
  have meas : MeasurableSet (G.position y ⁻¹' V) :=
    (G.continuous_position.comp (continuous_const.prodMk continuous_id')).measurable mv
  refine ⟨U ∪ G.position y ⁻¹' V,mu.union meas,?_,Prod.swap ⁻¹' X,measurable_swap mx,?_,?_⟩
  · have ne : 0 ≤ ∫ z, cost z := integral_nonneg budget.nonneg
    have paid := (entering_width budget smooth board mv).trans (add_le_add cv le_rfl)
    apply (mul_le_mul_right ((measure_union_le ..).trans (add_le_add bound paid)) _).trans
    rw [← ENNReal.ofReal_add (by positivity) ne,← ENNReal.ofReal_add (by positivity) ne,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have bill := mass.trans (mul_le_mul_of_nonneg_left (waste.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide : 18 ≤ 23)) pc.le)) pd.le)
    have small := (div_le_iff₀ (by positivity)).mp big
    linarith only [mul_le_mul_of_nonneg_right small (pow_nonneg px.le 35),
      mul_le_mul_of_nonneg_right fee (pow_nonneg px.le 36),
      mul_le_mul_of_nonneg_left bill (show 0 ≤ radius * x ^ 12 by positivity)]
  · have swap : MeasurePreserving Prod.swap (volume : Measure Point) volume :=
      Measure.measurePreserving_swap
    exact (swap.measure_preimage mx.nullMeasurableSet).trans_le cx
  intro z hz atY out
  refine ⟨flat z hz atY (fun h => out (.inl h)),?_⟩
  intro clean bit
  obtain ⟨here,i,hit,eq⟩ := high_mem pp bit
  have pos : z.swap.1 = move G y z.swap.2 (G.position y (G.label z.swap)) := by
    rw [move,G.label_position,G.position_label]
  have tilt : (P.pinwheelCompletion (.inl i)).inclination = p := eq
  have h := read _ atY (fun h => out (.inr h)) z.swap ⟨here.2,here.1⟩ pos clean (.inl i)
    ((P.tile i).openTile_subset_closedTile hit)
  rwa [tilt,show p * x ^ 6 * (1 / x ^ 6) = p by field_simp] at h

end TraceGrid

end SquarePacking.WastedSpace.SharpWaste.Gap
