module

public import SquarePacking.WastedSpace.SharpWaste.ShortBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Short trace and tilt estimates on eligible rows

At fixed tolerance the exceptional area is bounded by a multiple
of E/(r e³), with r the radius of a short trace. The estimate thus
improves on the area scale E/e³ whenever r tends to infinity.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

def ShortFit {ι : Type*} (tile : ι → UnitSquare) (δ r α e : ℝ) (z : Point) : Prop :=
  let s := signedField tile δ z
  |‖capField tile δ z‖ - abs s| ≤ 2 * α * e ∧
  (∀ y ∈ rowSpan z.1 r, ‖capField tile δ (y, z.2) - capField tile δ z‖ ≤ α * e) ∧
  ∃ c : ℂ, ‖c‖ = 1 ∧
    (∫ y in rowSpan z.1 r, sectionError (rowCharacter tile z.2) c s y) ≤
      (1 + 12 * Real.pi) * α * e * r ^ 2

theorem short_traces {M α : ℝ} (hm : 10 ≤ M) (ha : 0 < α) (ha' : α ≤ 1 / 4) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {e δ r : ℝ}, 0 < e → e ≤ 1 → 0 < δ → δ ≤ Real.pi / 8 → 0 < r → r ≤ 1 / e →
      let tile := P.pinwheelCompletion
      ∃ S : Set Point, MeasurableSet S ∧
        volume S ≤ ENNReal.ofReal (C * P.waste / (r * e ^ 3)) ∧
        ∀ z ∈ box 0 L, z ∉ S → horizontalFlat tile M e α z →
        ∀ {T : ℝ}, (T + α) * e ≤ δ / 2 → (T + α) ^ 2 * e ≤ α →
          ‖capField tile δ z‖ ∈ Icc (3 * α * e) (T * e) → ShortFit tile δ r α e z := by
  obtain ⟨A, C, pa, pc, band⟩ := short_band hm ha ha'
  let b := (diskArea 10).toReal
  have nb : 0 ≤ b := ENNReal.toReal_nonneg
  have pm : 0 < M := by linarith
  let K := 2 * C * (100 * M + 1) ^ 2 * b / α
  have nk : 0 ≤ K := by unfold K; positivity
  refine ⟨A + K, by positivity, ?_⟩
  intro n L P hl e δ r pe se hp hs pr sr tile
  have hd := P.pinwheelCompletion_disjoint hl hl
  have ne := P.waste_nonneg hl hl
  have vol : volume (⋃ i, (tile i).closedTile)ᶜ = ENNReal.ofReal P.waste :=
    P.volume_pinwheelCompletion_uncovered hl
  obtain ⟨iw, mass⟩ := integral_wasteAt tile (vol.trans_ne ENNReal.ofReal_ne_top)
  rw [vol, ENNReal.toReal_ofReal ne] at mass
  obtain ⟨S, ms, size, keep⟩ := band P hl pe se
  let f := traceExcess tile δ r α e
  have mv := measurable_verticalCharacter hd
  have nv (p) : ‖verticalCharacter tile p‖ = 1 := norm_axialPhase ..
  have mf : Measurable f := measurable_shortError mv
    (contDiff_signedField tile hd hp).continuous.measurable _ _
  have bf (p) : f p ∈ Icc 0 (4 * r) :=
    shortError_bound mv nv _ pr (by positivity : 0 ≤ 3 * α * e) p
  have cap (p) : ‖f p‖ ≤ 4 * r := by rw [Real.norm_eq_abs, abs_of_nonneg (bf p).1]; exact (bf p).2
  have fi : IntegrableOn f (box 0 L) :=
    (integrableOn_const (C := 4 * r) (compact_box _ _).measure_ne_top).mono'
      mf.aestronglyMeasurable (ae_of_all _ cap)
  have row (t x R) : IntegrableOn (fun y => f (y, t)) (rowSpan x R) :=
    (integrableOn_const (C := 4 * r) measure_Icc_lt_top.ne).mono'
      (mf.comp (measurable_id'.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun y => cap _)
  obtain ⟨g, ig, ng, cost, matchg⟩ := row_cover (measurable_wasteAt tile) iw
    (wasteAt_nonneg tile) mf (fun p => (bf p).1) fi row (one_div_pos.mpr pe)
    (by positivity : 0 ≤ 100 * M / e) (by positivity : 0 ≤ C * r / e)
  rw [mass] at cost
  have cut : 0 < α * e * r ^ 2 := by positivity
  let U := {z | α * e * r ^ 2 ≤ g z}
  have u : volume U ≤ ENNReal.ofReal (K * P.waste / (r * e ^ 3)) := by
    apply (tail_volume ig ng cut).trans
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ cut]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * (1 / e))
    apply cost.trans_eq
    unfold K b
    field_simp
  refine ⟨S ∪ toMeasurable volume U, ms.union (measurableSet_toMeasurable ..), ?_, ?_⟩
  · apply (measure_union_le ..).trans
    rw [measure_toMeasurable, add_mul, add_div, ENNReal.ofReal_add (by positivity) (by positivity)]
    apply add_le_add (size.trans (ENNReal.ofReal_le_ofReal ?_)) u
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      ((mul_le_mul_of_nonneg_right sr (by positivity : 0 ≤ e ^ 3)).trans_eq (by field_simp))
  intro z hz out flat T room low tilt
  obtain ⟨mag, var, localFit⟩ := keep z (fun h => out (Or.inl h)) flat hp hs room low tilt
  have h : g z ≤ α * e * r ^ 2 := le_of_not_ge fun h =>
    out (Or.inr (subset_toMeasurable volume U h))
  rw [matchg z hz (localFit pr sr)] at h
  have sub : rowSpan z.1 r ⊆ rowSpan z.1 (2 * (1 / e)) :=
    Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨mag, fun y hy => var y (sub hy), traceIntercept (verticalCharacter tile)
    (signedField tile δ) z, by simp [traceIntercept, nv], ?_⟩
  unfold f traceExcess shortError at h
  have h' := (le_max_left _ _).trans h
  unfold rowCharacter
  linarith only [h']

end SquarePacking.WastedSpace.SharpWaste
