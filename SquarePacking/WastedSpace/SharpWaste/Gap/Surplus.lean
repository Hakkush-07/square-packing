module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TwoVisits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Excluding a third excursion by the integrated variation budget
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real

variable {A B c E : ℝ} {X Z : Set ℝ} {f : ℝ → ℝ≥0∞}

/-- The extra two trips can occur only on a small set. Both tolls
are paid by the same entering-label integral. -/
theorem surplus (pc : 0 < c) (pa : 0 ≤ A) (pe : 0 ≤ E)
    (mx : MeasurableSet X) (mz : MeasurableSet Z) (sub : Z ⊆ X)
    (size : ENNReal.ofReal A ≤ volume X + ENNReal.ofReal (6 * E))
    (first : ∀ l ∈ X, ENNReal.ofReal (4 * c) ≤ f l)
    (extra : ∀ l ∈ Z, ENNReal.ofReal (6 * c) ≤ f l)
    (cost : (∫⁻ z, f z) ≤ ENNReal.ofReal ((4 * A + E) * c)) :
    volume Z ≤ ENNReal.ofReal (13 * E) := by
  let F := X.indicator (fun _ => ENNReal.ofReal (4 * c))
  let G := Z.indicator (fun _ => ENNReal.ofReal (2 * c))
  have h : (∫⁻ z, F z + G z) ≤ ENNReal.ofReal ((4 * A + E) * c) := by
    apply le_trans _ cost
    apply lintegral_mono
    intro z
    by_cases hit : z ∈ Z
    · simp only [F,G,indicator_of_mem (sub hit),indicator_of_mem hit,
        ← ENNReal.ofReal_add (by positivity : 0 ≤ 4 * c) (by positivity : 0 ≤ 2 * c)]
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (extra z hit)
    change F z + G z ≤ f z
    rw [show G z = 0 from indicator_of_notMem hit _,add_zero]
    by_cases good : z ∈ X
    · rw [show F z = _ from indicator_of_mem good _]
      exact first z good
    rw [show F z = 0 from indicator_of_notMem good _]
    exact zero_le
  unfold F G at h
  rw [lintegral_add_left (measurable_const.indicator mx),lintegral_indicator mx,
    lintegral_indicator mz,setLIntegral_const,setLIntegral_const] at h
  have fee := mul_le_mul_right size (ENNReal.ofReal (4 * c))
  rw [mul_add] at fee
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2 * c)).ne'
    ENNReal.ofReal_ne_top).mp
  apply ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top
    (ENNReal.ofReal_ne_top (r := 4 * c)) (ENNReal.ofReal_ne_top (r := A)))
  apply (add_le_add le_rfl fee).trans
  rw [← add_assoc,add_comm _ (ENNReal.ofReal (4 * c) * volume X)]
  apply (add_le_add h le_rfl).trans
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith [mul_nonneg pe pc.le])

/-- The surplus estimate in sample coordinates. Going to the original
labels and back costs the full distortion budget at most twice. -/
theorem remove_third {ι : Type} {tile : ι → UnitSquare} {δ y a b s r : ℝ}
    {v : Point → ℝ} {d : TransportDirection} {F : TransverseFlow v s} {w : ℝ → ℝ}
    {U : Set ℝ} (pc : 0 < c) (pa : 0 ≤ A) (pe : 0 ≤ E)
    (budget : EntryBudget tile δ d F r w) (hv : ContDiff ℝ 1 v) (hy : y ∈ Icc s r)
    (mass : (∫ z, w z) ≤ E) (length : A ≤ b - a + E)
    (mu : MeasurableSet U) (cu : volume U ≤ ENNReal.ofReal (4 * E))
    (mf : Measurable f) (cost : (∫⁻ z, f z) ≤ ENNReal.ofReal ((4 * A + E) * c))
    (first : ∀ z ∈ Icc a b, z ∉ U → ENNReal.ofReal (4 * c) ≤ f (F.label (z, y))) :
    ∃ V : Set ℝ, MeasurableSet V ∧ volume V ≤ ENNReal.ofReal (18 * E) ∧
    ∀ z ∈ Icc a b, z ∉ V → z ∉ U ∧ f (F.label (z,y)) < ENNReal.ofReal (6 * c) := by
  let X := F.position y ⁻¹' (Icc a b \ U)
  let Z := X ∩ {z | ENNReal.ofReal (6 * c) ≤ f z}
  have mx : MeasurableSet X :=
    (F.continuous_position.comp (continuous_const.prodMk continuous_id')).measurable
      (measurableSet_Icc.diff mu)
  have mz : MeasurableSet Z := mx.inter (measurableSet_le measurable_const mf)
  have cx : ENNReal.ofReal A ≤ volume X + ENNReal.ofReal (6 * E) := by
    have incl : Icc a b ⊆ (F.position y '' X) ∪ U := by
      intro z hz
      by_cases mem : z ∈ U
      · exact .inr mem
      have eq : F.position y (F.label (z,y)) = z := F.position_label (z,y)
      exact .inl ⟨_,show F.label (z,y) ∈ X from
        (show F.position y (F.label (z,y)) ∈ Icc a b \ U by rw [eq]; exact ⟨hz,mem⟩),eq⟩
    have m := (measure_mono incl).trans ((measure_union_le ..).trans
      (add_le_add ((budget.image hv mx hy).trans (add_le_add le_rfl
        (ENNReal.ofReal_le_ofReal mass))) cu))
    rw [volume_Icc] at m
    apply ((ENNReal.ofReal_le_ofReal length).trans (ENNReal.ofReal_add_le ..)).trans
    apply (add_le_add m le_rfl).trans
    rw [add_assoc,add_assoc,← ENNReal.ofReal_add (by positivity) pe,
      ← ENNReal.ofReal_add pe (by positivity)]
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith))
  have px (z : ℝ) (hz : z ∈ X) : ENNReal.ofReal (4 * c) ≤ f z := by
    have p := first _ hz.1 hz.2
    rwa [F.label_position] at p
  have lim := surplus pc pa pe mx mz inter_subset_left cx px (fun _ h => h.2) cost
  let Y := F.position y '' Z
  have cy : volume Y ≤ ENNReal.ofReal (14 * E) := by
    apply (budget.image hv mz hy).trans ((add_le_add lim (ENNReal.ofReal_le_ofReal mass)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) pe]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨U ∪ toMeasurable volume Y,mu.union (measurableSet_toMeasurable ..),?_,?_⟩
  · apply (measure_union_le ..).trans
    rw [measure_toMeasurable]
    apply (add_le_add cu cy).trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  intro z hz out
  have free : z ∉ U := fun m => out (.inl m)
  refine ⟨free,lt_of_not_ge fun h => out (.inr (subset_toMeasurable volume Y ?_))⟩
  have eq : F.position y (F.label (z,y)) = z := F.position_label (z,y)
  exact ⟨F.label (z,y),⟨show F.position y (F.label (z,y)) ∈ Icc a b \ U by
    rw [eq]; exact ⟨hz,free⟩,h⟩,eq⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
