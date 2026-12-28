module

public import SquarePacking.WastedSpace.SharpWaste.Typical.Tiles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform controls for the passage to actual lines
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Typical

open Spans Charging Filter

/-- The smoothing error on actual inclinations is small in unscaled L¹
outside a set of labels of arbitrarily small relative width. -/
theorem raw_sections {M q τ : ℝ} (pq : 0 < q) (pt : 0 < τ) :
    ∀ᶠ x : ℝ in atTop, ∀ {n : ℕ} {δ a u η : ℝ}
      (P : Packing (Fin n) (x ^ 30) (x ^ 30)), P.waste ≤ M * x ^ 18 →
      0 < δ → δ ≤ Real.pi / 8 → Separated P.pinwheelCompletion δ x a u η →
      ∀ j : TransportDirection,
      ∃ X : Set ℝ, volume X ≤ ENNReal.ofReal (q * x ^ 30) ∧ ∀ y ∉ X,
        (∫⁻ t, ENNReal.ofReal |magnitude P.pinwheelCompletion δ j (y,t) -
          raw P.tile (j.physical (y,t))|) ≤ ENNReal.ofReal τ := by
  obtain ⟨C,pc,err⟩ := raw_total
  filter_upwards [eventually_ge_atTop (1 : ℝ),eventually_ge_atTop (C * M / (q * τ))]
    with x hx large
  intro n δ a u η P low hp hs sep j
  have hl : 0 ≤ x ^ 30 := by positivity
  let tile := P.pinwheelCompletion
  let e := fun z => ENNReal.ofReal |(|signedField tile δ z| - raw P.tile z)|
  have me : Measurable e := by
    have ms := (contDiff_signedField tile (P.pinwheelCompletion_disjoint hl hl) hp).continuous
    exact (ms.abs.measurable.sub (measurable_tileField _ P.disjoint _)).norm.ennreal_ofReal
  have b : (∫⁻ y, lineMass j e y) ≤ ENNReal.ofReal (q * x ^ 30 * τ) := by
    rw [lintegral_lineMass j me]
    refine (err P hl hp hs sep).trans (ENNReal.ofReal_le_ofReal ?_)
    have fee := (div_le_iff₀ (by positivity : 0 < q * τ)).mp
      (large.trans (le_self_pow₀ hx (by decide : 12 ≠ 0)))
    linarith only [mul_le_mul_of_nonneg_left low pc.le,
      mul_le_mul_of_nonneg_right fee (by positivity : 0 ≤ x ^ 18)]
  obtain ⟨X,_,cx,get⟩ := width_markov (measurable_lineMass j me) pt b
  refine ⟨X,cx,?_⟩
  intro y out
  simp only [magnitude,sep.norm hs]
  exact get y out

/-- All estimates with fixed cutoffs. In particular T can be chosen
before shrinking the width of the band around the middle inclination. -/
structure Section (f g α : ℝ → ℝ) (x a u T η τ v : ℝ) : Prop where
  mg : Measurable g
  ma : Measurable α
  signed : ∀ t, g t = |f t|
  bounded : ∀ t, g t ≤ T / x ^ 12
  angles : ∀ t, 0 ≤ α t ∧ α t ≤ 1 ∧ (α t ≤ η / x ^ 12 ∨ (a - u) / x ^ 12 ≤ α t)
  outside : ∀ t ∉ Icc 0 (x ^ 30), α t = 0
  zero : ∀ t ∉ zone x, g t = 0
  error : (∫⁻ t, ENNReal.ofReal |g t - α t|) ≤ ENNReal.ofReal τ
  low : smallMoment g (η / x ^ 12) ≤ ENNReal.ofReal v

theorem sections {M q v : ℝ} (hm : 1 ≤ M) (pq : 0 < q) (pv : 0 < v) :
    ∃ T η : ℝ, 0 < T ∧ 0 < η ∧ ∀ {τ : ℝ}, 0 < τ → ∀ᶠ x : ℝ in atTop,
    ∀ {n : ℕ} {δ a u L : ℝ}, L = x ^ 30 → ∀ P : Packing (Fin n) L L, P.waste ≤ M * x ^ 18 →
      0 < δ → δ ≤ Real.pi / 8 → Separated P.pinwheelCompletion δ x a u η →
      ∀ j : TransportDirection,
      ∃ X : Set ℝ, volume X ≤ ENNReal.ofReal (3 * q * x ^ 30) ∧ ∀ y ∉ X,
        Section (traceLine P.pinwheelCompletion δ j y)
          (fun t => magnitude P.pinwheelCompletion δ j (y,t))
          (fun t => raw P.tile (j.physical (y,t))) x a u T η τ v := by
  have pm := zero_lt_one.trans_le hm
  obtain ⟨T,pt,reg⟩ := regular_sections pm pq
  obtain ⟨η,ph,_,mom⟩ := moment_sections hm pq pv
  refine ⟨T,η,pt,ph,?_⟩
  intro τ pτ
  filter_upwards [mom,raw_sections (M := M) pq pτ,eventually_gt_atTop (0 : ℝ)] with x low near px
  rintro n δ a u _ rfl P w hp hs sep j
  obtain ⟨X,cx,bound⟩ := reg px P w hp hs j
  obtain ⟨Y,cy,small⟩ := low P w hp hs j
  obtain ⟨Z,cz,err⟩ := near P w hp hs sep j
  refine ⟨X ∪ Y ∪ Z,?_,?_⟩
  · refine (measure_union_le _ _).trans ((add_le_add
      ((measure_union_le _ _).trans (add_le_add cx cy)) cz).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  intro y out
  obtain ⟨_,line⟩ := bound y (fun e => out (.inl (.inl e)))
  have hl : 0 ≤ x ^ 30 := by positivity
  have hd := P.pinwheelCompletion_disjoint hl hl
  have path : Continuous (fun t => j.physical (y,t)) :=
    j.physical.continuous.comp (continuous_const.prodMk continuous_id')
  refine ⟨?_,(measurable_tileField _ P.disjoint _).comp path.measurable,fun _ => sep.norm hs _,
    fun t => (sep.norm hs _).trans_le (line.max_bound t),?_,?_,?_,
    err y (fun e => out (.inr e)),small y (fun e => out (.inl (.inr e)))⟩
  · simp only [magnitude,sep.norm hs]
    exact ((contDiff_signedField _ hd hp).continuous.comp path).abs.measurable
  · intro t
    rw [← raw_completion P hl]
    exact sep.raw_bounds hd hs ph _
  · intro t ht
    apply tileField_of_outside
    intro i hi
    have h := P.openTile_subset i hi
    cases j
    · exact ht (Ioo_subset_Icc_self h.2)
    exact ht (Ioo_subset_Icc_self h.1)
  intro t ht
  unfold magnitude
  rw [cap_outside hl hp hs j (t := t) (by
    unfold zone at ht
    simp only [mem_Icc,not_and] at ht
    by_cases h : t ≤ -1
    · exact .inl h
    exact .inr (by linarith [lt_of_not_ge (ht (by linarith))])),norm_zero]

end SquarePacking.WastedSpace.SharpWaste.Typical
