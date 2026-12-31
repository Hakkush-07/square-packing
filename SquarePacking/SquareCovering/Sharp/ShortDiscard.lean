module

public import SquarePacking.SquareCovering.Sharp.ShortModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # From the local trace average to an exceptional area -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L K e δ α τ T R : ℝ} {z : Point}


def gapAllowance (K α : ℝ) :=
  2 * shortFactor K α * (1000 + 1) ^ 2 * (diskArea 12).toReal / α

theorem short_discard (c : Covers t (rect L L)) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (he : 0 < e) (ha : 0 < α) (pr : 0 < R) :
    ∃ U : Set Point, MeasurableSet U ∧
      volume U ≤ ENNReal.ofReal (gapAllowance K α * (n - L ^ 2 : ℝ) / (R * e ^ 3)) ∧
      ∀ z ∈ box 0 L, z ∉ U →
      rowMass (shortGap t L δ R α e) (2 * (1 / e)) z ≤
        shortFactor K α * R / e * (∫ p in box z (1000 / e), density t L 12 p) →
      shortGap t L δ R α e z ≤ α * e * R ^ 2 := by
  let f := shortGap t L δ R α e
  have mv := measurable_vertical (complete t L)
  have nv (p) : ‖verticalCharacter (complete t L) p‖ = 1 := norm_axialPhase ..
  have ms : Measurable (signedTilt t L δ) :=
    (Complex.continuous_re.comp (vector_continuous t L hp hs)).measurable
  have mf : Measurable f := measurable_shortError mv ms _ _
  have bf (p) : f p ∈ Icc 0 (4 * R) :=
    shortError_bound mv nv _ pr (by positivity : 0 ≤ 3 * α * e) p
  have cap (p) : ‖f p‖ ≤ 4 * R := by rw [Real.norm_eq_abs, abs_of_nonneg (bf p).1]; exact (bf p).2
  have fi : IntegrableOn f (box 0 L) :=
    (integrableOn_const (C := 4 * R) (compact_box _ _).measure_ne_top).mono'
      mf.aestronglyMeasurable (ae_of_all _ cap)
  have row (u x r) : IntegrableOn (fun y => f (y, u)) (rowSpan x r) :=
    (integrableOn_const (C := 4 * R) measure_Icc_lt_top.ne).mono'
      (mf.comp (measurable_id'.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun y => cap _)
  have nc := shortFactor_nonneg hk α
  obtain ⟨iw, mass⟩ := density_integral c hl 12
  obtain ⟨g, ig, ng, cost, matchg⟩ := row_cover (continuous_density ..).measurable iw
    (fun _ => ENNReal.toReal_nonneg) mf (fun p => (bf p).1) fi row (one_div_pos.mpr he)
    (by positivity : 0 ≤ 1000 / e) (by positivity : 0 ≤ shortFactor K α * R / e)
  rw [mass] at cost
  let V := {z | α * e * R ^ 2 ≤ g z}
  refine ⟨toMeasurable volume V, measurableSet_toMeasurable .., ?_, ?_⟩
  · rw [measure_toMeasurable]
    have cut : 0 < α * e * R ^ 2 := by positivity
    apply (tail_volume ig ng cut).trans
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ cut]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * (1 / e))
    apply cost.trans_eq
    unfold gapAllowance
    field_simp
  intro z hz out localFit
  have low : g z ≤ α * e * R ^ 2 := le_of_not_ge fun h => out (subset_toMeasurable volume V h)
  exact (matchg z hz localFit).symm.trans_le low

theorem gap_discard (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (he : 0 < e) (ha : 0 < α) (pr : 0 < R) :
    ∃ U : Set Point, MeasurableSet U ∧
      volume U ≤ ENNReal.ofReal ((8 / α) * (n - L ^ 2 : ℝ) / (R * e)) ∧
      ∀ z ∉ U, traceCost t L R z ≤ α * e * R ^ 2 := by
  obtain ⟨ii, cost⟩ := trace_mass c hl opt pr
  let U := {z | α * e * R ^ 2 ≤ traceCost t L R z}
  refine ⟨toMeasurable volume U, measurableSet_toMeasurable .., ?_,
    fun _ hz => le_of_not_ge fun h => hz (subset_toMeasurable volume U h)⟩
  rw [measure_toMeasurable]
  have cut : 0 < α * e * R ^ 2 := by positivity
  apply (tail_volume ii (fun _ => integral_nonneg fun _ => norm_nonneg _) cut).trans
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_of_nonneg_right cost cut.le).trans_eq
  field_simp

end SquarePacking.SquareCovering.Sharp
