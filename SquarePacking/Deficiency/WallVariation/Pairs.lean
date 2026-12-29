module

public import SquarePacking.Deficiency.WallPhase
public import SquarePacking.WastedSpace.SharpWaste.Spans.CapLines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local variation between paired trajectories

Integrate the cost only on the enlarged rectangle. Its height can
be fixed before selecting the good starting points. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallVariation

open WastedSpace.SharpWaste

open Spans
open scoped Interval

variable {ι : Type} {tile : ι → UnitSquare} {v : Point → ℝ}
    {l r y δ p u h : ℝ} {F : TransverseFlow v l} {D : ℝ → ℝ}
    {d : TransportDirection} {I J G : Set ℝ} {w : Point → ℝ≥0∞}

theorem path_bound (budget : EntryBudget tile δ d F r D)
    (hv : ContDiff ℝ 1 v) (hy : y ∈ Icc l r) (pu : 0 < u) (su : u ≤ 1 / 2)
    (mi : MeasurableSet I) (sub : I ⊆ Icc l r) (mg : MeasurableSet G)
    (safe : ∀ z ∈ G, Safe F D y p u (p * u) z) (mw : Measurable w) :
    (∫⁻ a, w (flight F y id a) ∂pathMeasure I G) ≤ ENNReal.ofReal 3 * ∫⁻ a, w a := by
  rw [pathMeasure, lintegral_prod _ (show Measurable (fun a => w (flight F y id a))
    from mw.comp (flight_measurable hv measurable_id)).aemeasurable, Measure.volume_eq_prod,
    lintegral_prod _ mw.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply le_trans _ (setLIntegral_le_lintegral I _)
  apply setLIntegral_mono' mi
  intro t ht
  exact (safe_marginal budget hv hy mg safe pu.le su (sub ht) (fun z => w (t,z))).trans
    (by gcongr; linarith)

private theorem line_sum (mw : Measurable w) (h : ℝ) :
    (∫⁻ a : Point, lineError (w ∘ Prod.swap) (2 * |h|) a.2 a.1) =
      ENNReal.ofReal (4 * |h|) * ∫⁻ a, w a := by
  have m : Measurable (fun a : Point => lineError (w ∘ Prod.swap) (2 * |h|) a.2 a.1) :=
    (line_measurable (mw.comp measurable_swap) _).comp measurable_swap
  rw [Measure.volume_eq_prod, lintegral_prod _ m.aemeasurable]
  simp only [line_integral (mw.comp measurable_swap) (by positivity : 0 ≤ 2 * |h|),
    Function.comp_apply, Prod.swap_prod_mk]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_prod _ mw.aemeasurable,
    show 2 * (2 * |h|) = 4 * |h| by ring]

/-- The variation cost is proportional to the actual shift, even
if the entry budget used a much wider neighborhood. -/
theorem pair_variation (budget : EntryBudget tile δ d F r D)
    (hv : ContDiff ℝ 1 v) (hy : y ∈ Icc l r) (pu : 0 < u) (su : u ≤ 1 / 2)
    (mi : MeasurableSet I) (sub : I ⊆ Icc l r) (mg : MeasurableSet G)
    (safe : ∀ z ∈ G, Safe F D y p u (p * u) z)
    (pp : 0 < p) (near : |h| ≤ p) (large : 2 * (p * u) ≤ |h|)
    (mj : MeasurableSet J)
    (room : ∀ z ∈ G, ∀ t ∈ I,
      Icc (move F y t z - 2 * |h|) (move F y t z + 2 * |h|) ⊆ J)
    {q : Point → ℝ} (mw : Measurable w)
    (lines : Controlled (q ∘ Prod.swap) (w ∘ Prod.swap)) :
    pairMass I G (q ∘ flight F y id) (q ∘ flight F y (fun z => z + h)) Spans.difference ≤
      ENNReal.ofReal (12 * |h|) * ∫⁻ a in I ×ˢ J, w a := by
  let b := (I ×ˢ J).indicator w
  have mb := mw.indicator (mi.prod mj)
  have ml : Measurable (fun a : Point => lineError (b ∘ Prod.swap) (2 * |h|) a.2 a.1) :=
    (line_measurable (mb.comp measurable_swap) _).comp measurable_swap
  have k := path_bound budget hv hy pu su mi sub mg safe ml
  rw [line_sum mb, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),
    show 3 * (4 * |h|) = 12 * |h| by ring, show (∫⁻ a, b a) = _ from
      lintegral_indicator (mi.prod mj) (f := w)] at k
  apply le_trans _ k
  apply lintegral_mono_ae
  filter_upwards [path_mem mi mg] with a ha
  rcases a with ⟨t,z⟩
  obtain ⟨ht,hz⟩ := ha
  have sp := entry_spacing budget hv hy pp (by nlinarith) (safe z hz)
    (u := z+h) (by simpa using near) t (sub ht)
  have sep : |move F y t (z+h) - move F y t z| ≤ 2 * |h| := by
    rw [add_sub_cancel_left] at sp
    linarith [(abs_sub_abs_le_abs_sub _ _).trans sp]
  apply (lines (move F y t z) (move F y t (z+h)) t).trans
  apply (in_line (w := w ∘ Prod.swap) (t := t) sep).trans
  apply setLIntegral_mono' measurableSet_Icc
  intro x hx
  change w (t,x) ≤ b (t,x)
  exact le_of_eq (indicator_of_mem (show (t,x) ∈ I ×ˢ J from
    ⟨ht,room z hz t ht hx⟩) w).symm

end SquarePacking.Deficiency.WallVariation
