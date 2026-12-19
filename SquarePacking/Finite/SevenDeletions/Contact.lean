module

public import SquarePacking.Finite.SevenDeletions.Perturbation
import Mathlib.MeasureTheory.Integral.Indicator

/-! # Counting shifted selectors at a nonintegral endpoint

The perturbed tiles may overlap. Almost every selector eventually belongs
to at most one of them. Remove the shared parameters from every claim and
let their measure tend to zero.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace SquarePacking.Finite.SevenDeletions
open Projection Perturbation

/-- A fixed oblique projection level has zero mass. On each horizontal
or vertical parameter line the projection is affine with nonzero slope. -/
def Field.Diffuse (F : Field) : Prop :=
  ∀ v : Point, v.1 ≠ 0 → v.2 ≠ 0 → ∀ a : ℝ, F.μ {z | F.value z v = a} = 0

/-- On a tagged parameter line the shift and the fixed coordinate contribute
only to the intercept. Each level therefore meets the line at most once. -/
theorem Field.diffuse_of_lines {F : Field} {ι : Type*} [Countable ι]
    (weight : ι → Measure ℝ) [∀ i, NullSingletonClass (weight i)]
    (line : ι → ℝ → Parameter) (embed : ∀ i, MeasurableEmbedding (line i))
    (mass : F.μ = Measure.sum fun i => (weight i).map (line i))
    (rows : ∀ i (v : Point), ∃ b : ℝ,
      (∀ x, F.value (line i x) v = x * v.1 + b) ∨
      (∀ x, F.value (line i x) v = x * v.2 + b)) :
    F.Diffuse := by
  intro v hx hy a
  rw [mass, Measure.sum_apply_eq_zero]
  intro i
  rw [(embed i).map_apply]
  apply Set.Subsingleton.measure_zero
  intro x ex y ey
  change F.value (line i x) v = a at ex
  change F.value (line i y) v = a at ey
  obtain ⟨b, h | h⟩ := rows i v
  · rw [h] at ex ey
    exact mul_right_cancel₀ hx (add_right_cancel (ex.trans ey.symm))
  · rw [h] at ex ey
    exact mul_right_cancel₀ hy (add_right_cancel (ex.trans ey.symm))

private theorem Field.unique_of_order {F : Field} (hf : F.Diffuse) (L : ℝ)
    {q r : UnitSquare} {v : Point} (hv : Axis v ∨ (v.1 ≠ 0 ∧ v.2 ≠ 0))
    (h : upper q v ≤ lower r v) :
    ∀ᵐ z ∂F.μ, ∀ᶠ m in atTop, z ∈ F.claim (move L m q) → z ∉ F.claim (move L m r) := by
  have axis : ∀ᵐ z ∂F.μ, F.value z v = upper q v → Axis v := by
    rcases hv with ha | ⟨hx, hy⟩
    · exact ae_of_all _ fun _ _ => ha
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hf v hx hy (upper q v))] with z hz
      exact fun he => (hz he).elim
  filter_upwards [axis] with z hz
  by_cases left : upper q v < F.value z v
  · filter_upwards [(projection_limits L q v).2.eventually (gt_mem_nhds left)] with m hm
    exact fun hq => (hm.not_ge (Projection.claim hq v).2).elim
  by_cases right : F.value z v < lower r v
  · filter_upwards [(projection_limits L r v).1.eventually (lt_mem_nhds right)] with m hm
    exact fun _ hr => hm.not_ge (Projection.claim hr v).1
  -- A common limit value must be the common support on a coordinate axis.
  have eq : F.value z v = upper q v := by linarith
  have er : F.value z v = lower r v := by linarith
  filter_upwards [withdraw L q (hz eq), withdraw L r (hz eq)] with m hq hr
  intro h₁ h₂
  by_cases he : Int.fract (upper q v) = Int.fract L
  · exact (hq.2 he).not_ge (eq ▸ (Projection.claim h₁ v).2)
  · rw [← eq, er] at he
    exact (hr.1 he).not_ge (er ▸ (Projection.claim h₂ v).1)

theorem Field.unique {F : Field} (hf : F.Diffuse) (L : ℝ) {q r : UnitSquare}
    (hd : Disjoint q.openTile r.openTile) :
    ∀ᵐ z ∂F.μ, ∀ᶠ m in atTop, z ∈ F.claim (move L m q) → z ∉ F.claim (move L m r) := by
  obtain ⟨v, hv, h | h⟩ := separate hd
  · exact Field.unique_of_order hf L hv h
  · filter_upwards [Field.unique_of_order hf L hv h] with z hz
    filter_upwards [hz] with m hm
    exact fun hq hr => hm hr hq

/-- Off the set B of multiple claims the ordinary disjoint sum applies.
Each tile loses at most the mass of B, which tends to zero. -/
theorem Field.limit_bound (F : Field) {n : ℕ} {T : ℝ} (tile : ℕ → Fin n → UnitSquare)
    (covers : ∀ᶠ m in atTop, ∀ i, T ≤ F.μ.real (F.claim (tile m i)))
    (unique : ∀ᵐ z ∂F.μ, ∀ᶠ m in atTop, ∀ i j, i ≠ j →
       z ∈ F.claim (tile m i) → z ∉ F.claim (tile m j)) :
    n * T ≤ F.μ.real univ := by
  let A (m : ℕ) (i : Fin n) := F.claim (tile m i)
  let B (m : ℕ) := ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), A m i ∩ A m j
  have meas (m) : MeasurableSet (B m) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => MeasurableSet.iUnion
      fun _ => (F.measurable (tile m i)).inter (F.measurable (tile m j))
  have hz : ∀ᵐ z ∂F.μ, ∀ᶠ m in atTop, z ∈ B m ↔ z ∈ (∅ : Set Parameter) := by
    filter_upwards [unique] with z hu
    filter_upwards [hu] with m hm
    simp only [B, mem_iUnion, mem_inter_iff, notMem_empty, iff_false, not_exists]
    exact fun i j hij h => hm i j hij h.1 h.2
  have lim := tendsto_measure_of_ae_tendsto_indicator atTop MeasurableSet.empty meas
    MeasurableSet.univ F.finite (Eventually.of_forall fun _ => subset_univ _) hz
  rw [measure_empty] at lim
  have h0 : Tendsto (fun m => F.μ.real (B m)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero, measureReal_def] using
      (ENNReal.tendsto_toReal (by simp : (0 : ENNReal) ≠ ⊤)).comp lim
  have hlim : Tendsto (fun m => (n : ℝ) * (T - F.μ.real (B m))) atTop (𝓝 (n * T)) := by
    simpa using (tendsto_const_nhds (x := (n : ℝ))).mul ((tendsto_const_nhds (x := T)).sub h0)
  apply le_of_tendsto hlim
  filter_upwards [covers] with m hc
  have fin : F.μ (B m) ≠ ⊤ :=
    ((measure_mono (subset_univ _)).trans_lt (lt_top_iff_ne_top.mpr F.finite)).ne
  have hd : Pairwise fun i j => Disjoint (A m i \ B m) (A m j \ B m) := by
    intro i j hij
    refine disjoint_left.mpr fun z hi hj => hi.2 ?_
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hij, hi.1, hj.1⟩⟩⟩
  calc
    _ = ∑ _ : Fin n, (T - F.μ.real (B m)) := by simp [mul_sub]
    _ ≤ ∑ i, F.μ.real (A m i \ B m) := Finset.sum_le_sum fun i _ =>
      (sub_le_sub (hc i) (le_refl _)).trans (le_measureReal_sdiff fin)
    _ ≤ _ := sum_mass_le F.finite (fun i => (F.measurable (tile m i)).diff (meas m)) hd

/-- Positive-tilt coverage suffices at the endpoint, even when the original
packing has aligned tiles or shared edges. -/
theorem Field.endpoint_bound {F : Field} (hf : F.Diffuse) {L T : ℝ}
    (hL : Int.fract L ≠ 0)
    (cover : ∀ q : UnitSquare, q.closedTile ⊆ rect L L → Tilted q → T ≤ F.μ.real (F.claim q))
    {n : ℕ} (P : Packing (Fin n) L L) : n * T ≤ F.μ.real univ := by
  apply F.limit_bound (fun m i => move L m (P.tile i))
  · exact eventually_all.mpr fun i =>
      (fits hL (P.contained i)).mono fun _ h => cover _ h.1 h.2
  · simp only [eventually_all]
    exact fun i j hij => Field.unique hf L (P.disjoint hij)

end SquarePacking.Finite.SevenDeletions
