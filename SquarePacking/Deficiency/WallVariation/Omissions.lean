module

public import SquarePacking.Deficiency.WallVariation.Density
public import SquarePacking.WastedSpace.SharpWaste.Spans.LineCuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Omitting paths with large peaks

Control the maximum throughout the span by a single integral per
initial height. No measurability of a chosen maximizer is needed. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallVariation

open WastedSpace.SharpWaste

open Spans
open scoped Interval

variable {ι : Type} {tile : ι → UnitSquare} {v : Point → ℝ}
    {l r y t δ p u h H A : ℝ} {F : TransverseFlow v l} {D : ℝ → ℝ}
    {d : TransportDirection} {J G : Set ℝ} {q : Point → ℝ} {w : Point → ℝ≥0∞}

theorem omit_high (budget : EntryBudget tile δ d F r D)
    (hv : ContDiff ℝ 1 v) (speed : ∀ p, ‖v p‖ ≤ 1)
    (hy : y ∈ Icc l r) (ht : t ∈ Icc l r) (pu : 0 < u) (su : u ≤ 1 / 2)
    (mg : MeasurableSet G) (safe : ∀ z ∈ G, Safe F D y p u (p * u) z)
    (mj : MeasurableSet J) (room : ∀ z ∈ G, ∀ x ∈ Icc y t, move F y x z ∈ J)
    (mw : Measurable w) (along : Along q w) (ph : 0 < H)
    (start : ∀ z ∈ G, q (y, z) ≤ H / 2)
    (cost : (∫⁻ a in Icc y t ×ˢ J, w a) ≤ ENNReal.ofReal A) :
    ∃ Z : Set ℝ, MeasurableSet Z ∧ volume Z ≤ ENNReal.ofReal (6 * A / H) ∧
      ∀ z ∈ G, z ∉ Z → ∀ x ∈ Icc y t, q (x,move F y x z) ≤ H := by
  let b := (Icc y t ×ˢ J).indicator w
  have mb : Measurable b := mw.indicator (measurableSet_Icc.prod mj)
  let g := fun z => ∫⁻ x in Icc y t, b (x,move F y x z)
  have mf : Measurable (fun a : Point => b (flight F y id a)) :=
    mb.comp (flight_measurable hv measurable_id)
  have meas : Measurable g := mf.lintegral_prod_left'
  have total : (∫⁻ z, G.indicator g z) ≤ ENNReal.ofReal (6 * A / H * (H / 2)) := by
    rw [lintegral_indicator mg, show 6 * A / H * (H / 2) = 3 * A by field_simp; ring,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
    have k := path_bound budget hv hy pu su measurableSet_Icc
      (Icc_subset_Icc hy.1 ht.2) mg safe mb
    rw [← iterated_eq mf, show (∫⁻ a, b a) = _ from
      lintegral_indicator (measurableSet_Icc.prod mj) (f := w)] at k
    exact k.trans (by gcongr)
  obtain ⟨Z,mz,small,good⟩ := width_markov (meas.indicator mg) (by positivity : 0 < H / 2) total
  refine ⟨Z,mz,small,?_⟩
  intro z hz out x hx
  have low := good z out
  rw [indicator_of_mem hz] at low
  have cmp := along F hv speed y x z
  rw [uIcc_of_le hx.1] at cmp
  have bd : ENNReal.ofReal |q (x,move F y x z) - q (y,z)| ≤ ENNReal.ofReal (H / 2) := by
    apply cmp.trans
    apply le_trans _ low
    apply le_trans _ (lintegral_mono_set (f := fun a => b (a,move F y a z))
      (Icc_subset_Icc le_rfl hx.2))
    apply setLIntegral_mono' measurableSet_Icc
    intro a ha
    exact le_of_eq (indicator_of_mem (show (a,move F y a z) ∈ Icc y t ×ˢ J from
      ⟨⟨ha.1,ha.2.trans hx.2⟩,room z hz a ⟨ha.1,ha.2.trans hx.2⟩⟩) w).symm
  have diff := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ H / 2)).mp bd
  linarith [(abs_le.mp diff).2, start z hz]

/-- Remove one exceptional set from both members of every pair. -/
theorem remove_both (mg : MeasurableSet G) (mj : MeasurableSet J) (h : ℝ) :
    ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ G ∧ volume (G \ S) ≤ 2 * volume J ∧
      ∀ z ∈ S, z ∉ J ∧ z + h ∉ J := by
  let T := (fun z : ℝ => z + h) ⁻¹' J
  have mt : MeasurableSet T := (measurable_id'.add_const h) mj
  have mv : volume T = volume J := (measurePreserving_add_right volume h).measure_preimage
    mj.nullMeasurableSet
  refine ⟨G \ (J ∪ T), mg.diff (mj.union mt), sdiff_subset, ?_,
    fun _ hz => ⟨fun m => hz.2 (.inl m), fun m => hz.2 (.inr m)⟩⟩
  apply (measure_mono (show G \ (G \ (J ∪ T)) ⊆ J ∪ T from by tauto_set)).trans
  exact (measure_union_le J T).trans (by rw [mv,two_mul])

end SquarePacking.Deficiency.WallVariation
