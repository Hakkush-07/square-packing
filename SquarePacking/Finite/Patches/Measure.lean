module

public import SquarePacking.Finite.FineGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rectangle measures for finite and periodic boards

A patch has constant density. Patches can overlap, including distinct
images of one orbit or supplements from opposite ends of a short strip.
Only the open mesh cells need to be compared.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite


namespace Patches
open scoped ENNReal NNReal

def Regular (p : Point) : Prop := ∀ r : ℚ, p.1 ≠ r ∧ p.2 ≠ r

theorem ae_regular : ∀ᵐ p : Point ∂volume, Regular p := by
  rw [Measure.volume_eq_prod]
  apply ae_all_iff.mpr
  intro r
  have h : ∀ᵐ x : ℝ ∂volume, x ≠ r :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton (r : ℝ))
  exact (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)

structure Patch where
  left : ℝ
  right : ℝ
  bottom : ℝ
  top : ℝ
  density : ℝ≥0

def Patch.region (r : Patch) : Set Point := Icc r.left r.right ×ˢ Icc r.bottom r.top

theorem Patch.meas (r : Patch) : MeasurableSet r.region :=
  measurableSet_Icc.prod measurableSet_Icc

def Patch.value (r : Patch) := r.region.indicator (fun _ => (r.density : ℝ≥0∞))

def Patch.μ (r : Patch) : Measure Point := r.density • volume.restrict r.region

instance (r : Patch) : IsFiniteMeasure r.μ := by
  have : IsFiniteMeasure (volume.restrict r.region) :=
    isFiniteMeasure_restrict.mpr (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  unfold Patch.μ
  infer_instance

def Patch.mass (r : Patch) (S : Set Point) := (r.density : ℝ) * volume.real (S ∩ r.region)

def Patch.cost (r : Patch) :=
  (r.density : ℝ) * (max (r.right - r.left) 0 * max (r.top - r.bottom) 0)

theorem Patch.full (r : Patch) {S : Set Point} (hs : r.region ⊆ S) : r.mass S = r.cost := by
  rw [Patch.mass, inter_eq_right.mpr hs]
  simp only [Patch.cost, Patch.region,
    measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
    Real.volume_Icc, ENNReal.toReal_ofReal']

variable {ι : Type} [Fintype ι] (R : ι → Patch)

def value (p : Point) := ∑ i, (R i).value p

theorem sum_measure :
    volume.withDensity (value R) = ∑ i, (R i).μ := by
  have h (i) : Measurable (R i).value := measurable_const.indicator (R i).meas
  have e : value R = ∑' i, (R i).value := by
    rw [tsum_fintype]
    ext p
    simp [value]
  rw [e, withDensity_tsum h, Measure.sum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [Patch.value, withDensity_indicator (R i).meas, withDensity_const]
  rfl

def board : Density where
  μ := volume.withDensity (value R)
  finite := by rw [sum_measure]; exact measure_ne_top _ _
  ac := withDensity_absolutelyContinuous _ _

theorem mass (S : Set Point) : (board R).μ.real S = ∑ i, (R i).mass S := by
  change (volume.withDensity _).real _ = _
  rw [sum_measure, measureReal_def, sum_apply, ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
  apply Finset.sum_congr rfl
  intro i _
  change ((R i).μ).real _ = _
  rw [Patch.μ, measureReal_nnreal_smul_apply, measureReal_restrict_apply' (R i).meas]
  rfl

theorem total : (board R).total = ∑ i, (R i).cost := by
  rw [Density.total, mass]
  exact Finset.sum_congr rfl fun i _ => (R i).full (subset_univ _)

/-- A local pattern may drop all patches outside the tested tile and all
extra supplement layers. Comparison is required only within the tile. -/
theorem compare {f : Point → ℝ≥0∞} {S : Set Point}
    (hs : MeasurableSet S) (h : ∀ p ∈ S, Regular p → value R p ≤ f p) :
    (board R).μ S ≤ volume.withDensity f S := by
  have le : (board R).μ.restrict S ≤ (volume.withDensity f).restrict S := by
    change (volume.withDensity _).restrict _ ≤ _
    rw [restrict_withDensity', restrict_withDensity']
    apply withDensity_mono
    filter_upwards [ae_restrict_of_ae ae_regular, ae_restrict_mem hs] with p hp hS
    exact h p hS hp
  simpa using le univ

theorem central {S : Set Point} (hs : MeasurableSet S)
    (h : ∀ p ∈ S, Regular p → 1 ≤ value R p) (B : Set Point) (hb : B ⊆ S) :
    volume.real B ≤ (board R).μ.real B := by
  have le : volume.restrict S ≤ (board R).μ := by
    rw [← withDensity_indicator_one hs]
    apply withDensity_mono
    filter_upwards [ae_regular] with p hp
    by_cases hm : p ∈ S
    · simpa [hm] using h p hm hp
    · simp [hm]
  apply ENNReal.toReal_mono (measure_ne_top_of_subset (subset_univ _) (board R).finite)
  rw [← Measure.restrict_eq_self volume hb]
  exact le B

theorem fine_eq {a b : ℝ} (same : ∀ p, Regular p → value R p = FineGrid.value a b p) :
    (board R).μ = (FineGrid.density a b).μ :=
  withDensity_congr_ae (ae_regular.mono same)

end Patches

end SquarePacking.Finite
