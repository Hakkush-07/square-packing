module

public import SquarePacking.SquareCovering.Sharp.LocalMass
public import SquarePacking.WastedSpace.SharpWaste.Velocity

/-! # Smoothing tile data without multiplying the values on overlaps -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste


variable {n : ℕ} {t : Fin n → UnitSquare} {L : ℝ}

/-- Give the exterior the upright angle. The center is immaterial for
weights that depend only on orientation. -/
def representative (t : Fin n → UnitSquare) (L : ℝ) (x : Point) : UnitSquare :=
  ⟨0, ownerAngle t L x⟩

def raw (t : Fin n → UnitSquare) (L : ℝ) (a : UnitSquare → ℝ) (x : Point) :=
  a (representative t L x)

def average (t : Fin n → UnitSquare) (L : ℝ) (a : UnitSquare → ℝ) : Point → ℝ :=
  convolution (raw t L a) angleKernel (ContinuousLinearMap.mul ℝ ℝ) volume

theorem raw_measurable (t : Fin n → UnitSquare) (L : ℝ) (a : UnitSquare → ℝ) :
    Measurable (raw t L a) := by
  let F (b : ℝ) := a ⟨0, b⟩
  let U := ⋃ i, owned t L i
  have eq : raw t L a = fun x =>
      (∑ i, (owned t L i).indicator (fun _ => F (t i).angle) x) +
      Uᶜ.indicator (fun _ => F 0) x := by
    funext x
    change F (ownerAngle t L x) = _
    by_cases h : x ∈ U
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      rw [ownerAngle_eq hi, indicator_of_notMem (notMem_compl_iff.mpr h), add_zero,
        Finset.sum_eq_single i, indicator_of_mem hi]
      · exact fun j _ e => indicator_of_notMem
          (fun hj => disjoint_left.mp (owned_disjoint t L e) hj hi) _
      · simp
    · have off (i : Fin n) : x ∉ owned t L i := fun hx => h (mem_iUnion.mpr ⟨i, hx⟩)
      simp [ownerAngle, off, indicator_of_mem (mem_compl h)]
  rw [eq]
  exact (Finset.measurable_fun_sum _ fun i _ =>
    measurable_const.indicator (measurable_owned t L i)).add
      (measurable_const.indicator (MeasurableSet.iUnion (measurable_owned t L)).compl)

variable {a : UnitSquare → ℝ} {B : ℝ}

theorem raw_local (t : Fin n → UnitSquare) (L : ℝ) (b : ∀ q, |a q| ≤ B) :
    LocallyIntegrable (raw t L a) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hk
  exact (integrableOn_const (C := B) hk.measure_ne_top).mono'
    (raw_measurable ..).aestronglyMeasurable (ae_of_all _ fun x => b (representative t L x))

theorem average_regular (t : Fin n → UnitSquare) (L : ℝ) (b : ∀ q, |a q| ≤ B) :
    ContDiff ℝ ∞ (average t L a) :=
  compact_angleKernel.contDiff_convolution_right _ (raw_local t L b) contDiff_angleKernel

theorem average_eq (t : Fin n → UnitSquare) (L : ℝ) (a : UnitSquare → ℝ) (p : Point) :
    average t L a p = ∫ x, angleKernel (p - x) * raw t L a x :=
  integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

theorem average_close {p : Point} {r b : ℝ} (bound : ∀ q, |a q| ≤ B)
    (near : ∀ x ∈ disk p (1 / 200), |raw t L a x - b| ≤ r) :
    |average t L a p - b| ≤ r := by
  let k (x : Point) := angleKernel (p - x)
  have hi : Integrable k := integrable_angleKernel_sub p
  have one : (∫ x, k x) = 1 := integral_angleKernel_sub p
  have int : Integrable fun x => k x * raw t L a x :=
    hi.mul_bdd (raw_measurable ..).aestronglyMeasurable
      (ae_of_all _ fun x => bound (representative t L x))
  have eq : average t L a p - b = ∫ x, k x * (raw t L a x - b) := by
    simp_rw [mul_sub]
    rw [integral_sub int (hi.mul_const _), integral_mul_const, one, one_mul, average_eq]
  rw [eq, ← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le (hi.mul_const r) ?_).trans
  · rw [integral_mul_const, one, one_mul]
  exact ae_of_all _ fun x => by
    have h : 0 ≤ k x := angleKernel_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h]
    by_cases e : k x = 0
    · simp [e]
    exact mul_le_mul_of_nonneg_left (near x (angleKernel_support p e)) h

theorem average_bound (t : Fin n → UnitSquare) (L : ℝ) (b : ∀ q, |a q| ≤ B) (p : Point) :
    |average t L a p| ≤ B := by
  simpa using average_close (t := t) (L := L) (p := p) (b := 0) b
    (fun x _ => by simpa [raw] using b (representative t L x))

theorem average_zero (a : UnitSquare → ℝ) (zero : a ⟨0, 0⟩ = 0)
    {p : Point} (off : ∀ x ∈ disk p (1 / 200), x ∉ rect L L) :
    average t L a p = 0 := by
  rw [average_eq]
  apply integral_eq_zero_of_ae
  exact ae_of_all _ fun x => by
    dsimp only [Pi.zero_apply]
    by_cases h : angleKernel (p - x) = 0
    · rw [h, zero_mul]
    rw [raw, representative, ownerAngle_off (off _ (angleKernel_support p h)), zero, mul_zero]

end SquarePacking.SquareCovering.Sharp
