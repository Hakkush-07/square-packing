module

public import SquarePacking.SquareCovering.Rigidity.KernelBounds
public import SquarePacking.SquareCovering.Rigidity.Detection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Axial phase losses on interior sections -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

open Fourier Control

variable {n : ℕ} {t : Fin n → UnitSquare} {L u : ℝ} {m : ℕ} {a : UnitSquare → ℂ}

def loss (t : Fin n → UnitSquare) (L : ℝ) (m : ℕ) (a : UnitSquare → ℂ) (z : Point) :=
  1 - ‖phaseAverage t L (kernel m z) a‖

theorem loss_measurable (t : Fin n → UnitSquare) (L : ℝ) (m : ℕ) (a : UnitSquare → ℂ) :
    Measurable (loss t L m a) := by
  have each (i : Fin n) : Measurable (fun z => ∫ p in owned t L i, kernel m z p) :=
    ((kernel_continuous m).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (owned t L i))).measurable
  exact measurable_const.sub (Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (Complex.continuous_ofReal.measurable.comp (each i))).norm

theorem loss_range (c : Covers t (rect L L)) (hm : 0 < (m : ℝ))
    (ha : ∀ q, ‖a q‖ = 1) (z : Point) : loss t L m a z ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (phaseAverage_le c (kernel_integrable hm z) (kernel_nonneg m z)
    (kernel_mass hm z) ha), sub_le_self _ (norm_nonneg _)⟩

/-- The two sections stay one full test radius from the four walls.
The wall strips are charged separately by the collar estimate. -/
def SectionEstimate (K : ℝ) : Prop :=
  ∀ {n : ℕ} {t : Fin n → UnitSquare} {L A : ℝ}, 1 ≤ L → Covers t (rect L L) →
    1 ≤ A → (n : ℝ) - L ^ 2 ≤ A → ∀ {m : ℕ}, 4 ≤ (m : ℝ) →
    let J := Ioo (m : ℝ) (L - m)
    let H := K * (m + A * √(m : ℝ) + A ^ 2 / m)
    (∀ᵐ x : ℝ, x ∈ J → (∫ y in J, loss t L m horizontal (x, y)) ≤ H) ∧
    (∀ᵐ y : ℝ, y ∈ J → (∫ x in J, loss t L m vertical (x, y)) ≤ H)

private def test (t : Fin n → UnitSquare) (L u : ℝ) (m : ℕ) (a : UnitSquare → ℂ) :=
  (interiorBand t L u m).indicator fun z => 4 * loss t L m a z

private theorem admissible (hl : 0 ≤ L) (c : Covers t (rect L L)) (hm : 0 < (m : ℝ))
    (ha : ∀ q, ‖a q‖ = 1) :
    Integrable (test t L u m a) ∧ (∀ p, 0 ≤ test t L u m a p) ∧
    (∀ p, p ∉ band t L u → test t L u m a p = 0) := by
  unfold test
  refine ⟨(integrable_indicator_iff (measurable_interiorBand ..)).mpr ?_,
    indicator_nonneg fun p _ => mul_nonneg (by norm_num) (loss_range c hm ha p).1,
    fun p hp => indicator_of_notMem (fun e : p ∈ interiorBand t L u m => hp e.1) _⟩
  apply IntegrableOn.of_bound (lt_of_le_of_lt (measure_mono inter_subset_left)
    (lt_top_iff_ne_top.mpr (finite_band t hl u))) (measurable_const.mul
      (loss_measurable t L m a)).aestronglyMeasurable 4
  apply ae_of_all
  intro p
  obtain ⟨nn, le⟩ := loss_range c hm ha p
  change ‖4 * loss t L m a p‖ ≤ 4
  rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) nn)]
  linarith only [le]

private theorem restrict_test (c : Covers t (rect L L)) (hm : 0 < (m : ℝ))
    (ha : ∀ q, ‖a q‖ = 1) (X : ℝ → Point) (hx : Measurable X) {x H : ℝ}
    (hX : ∀ y, X y ∈ interiorBand t L u m → x ∈ Ioo (m : ℝ) (L - m) ∧ y ∈ Ioo (m : ℝ) (L - m))
    (nn : 0 ≤ H)
    (cap : x ∈ Ioo (m : ℝ) (L - m) →
      (∫ y in Ioo (m : ℝ) (L - m), loss t L m a (X y)) ≤ H) :
    (∫ y, test t L u m a (X y)) ≤ 4 * H := by
  let J := Ioo (m : ℝ) (L - m)
  by_cases e : x ∈ J
  · have i : IntegrableOn (fun y => loss t L m a (X y)) J :=
      IntegrableOn.of_bound (by simp [J]) ((loss_measurable t L m a).comp hx).aestronglyMeasurable
        1 (ae_of_all _ fun y => by
          rw [Real.norm_of_nonneg (loss_range c hm ha (X y)).1]
          exact (loss_range c hm ha (X y)).2)
    have le : (∫ y, test t L u m a (X y)) ≤
        ∫ y, J.indicator (fun y => 4 * loss t L m a (X y)) y := by
      refine integral_mono_of_nonneg (ae_of_all _ fun y =>
        indicator_nonneg (fun p _ => mul_nonneg (by norm_num) (loss_range c hm ha p).1) (X y))
        ((integrable_indicator_iff measurableSet_Ioo).mpr (i.const_mul 4)) ?_
      apply ae_of_all
      intro y
      simp only [test, J]
      by_cases h : X y ∈ interiorBand t L u m
      · rw [indicator_of_mem h, indicator_of_mem (hX y h).2]
      rw [indicator_of_notMem h]
      exact indicator_nonneg (fun w _ => mul_nonneg (by norm_num) (loss_range c hm ha (X w)).1) _
    rw [integral_indicator measurableSet_Ioo, integral_const_mul] at le
    exact le.trans (mul_le_mul_of_nonneg_left (cap e) (by norm_num))
  have z (y : ℝ) : test t L u m a (X y) = 0 :=
    indicator_of_notMem (fun h => e (hX y h).1) _
  simp_rw [z, integral_zero]
  positivity
private theorem budget {u M A K B : ℝ} (hu : 0 < u) (hm : 0 < M) (ha : 0 < A)
    (hk : 0 < K) (one : 1 ≤ u * M) (size : u * M ≤ B) :
    u * (4 * (K * (M + A * √M + A ^ 2 / M))) ≤
      (B + 4 * K * B) * (1 + A * √u + A ^ 2 * u ^ 2) := by
  have hb := one.trans size
  have b : 0 < B := zero_lt_one.trans_le hb
  have root : u * √M ≤ B * √u := by
    have v : √(u * M) ≤ B := (Real.sqrt_le_iff).mpr ⟨b.le, size.trans (by nlinarith)⟩
    have h := mul_le_mul_of_nonneg_right v (Real.sqrt_nonneg u)
    rw [Real.sqrt_mul hu.le, mul_right_comm, Real.mul_self_sqrt hu.le] at h
    exact h
  have inv : u / M ≤ B * u ^ 2 := by
    calc
      u / M = u * (1 / M) := by ring
      _ ≤ u * u := mul_le_mul_of_nonneg_left ((div_le_iff₀ hm).mpr one) hu.le
      _ ≤ B * u ^ 2 := by rw [← sq]; exact le_mul_of_one_le_left (sq_nonneg u) hb
  have step : u * (M + A * √M + A ^ 2 / M) ≤ B * (1 + A * √u + A ^ 2 * u ^ 2) := by
    rw [div_eq_mul_inv] at inv ⊢
    linarith only [size, mul_le_mul_of_nonneg_left root ha.le,
      mul_le_mul_of_nonneg_left inv (sq_nonneg A)]
  linarith only [mul_le_mul_of_nonneg_left step (by positivity : 0 ≤ 4 * K),
    (by positivity : 0 ≤ B * (1 + A * √u + A ^ 2 * u ^ 2))]

/-- Two interior section bounds suffice to control all the bands.
The radius is rounded up before applying either test. -/
theorem SectionEstimate.bands {K : ℝ} (est : SectionEstimate K) (hk : 0 < K) :
    ∃ B > (0 : ℝ), ∃ u₀ > (0 : ℝ), BandEstimate B u₀ := by
  obtain ⟨C, hc, bounds⟩ := kernel_bounds
  have cp := zero_lt_one.trans_le hc
  let B := 4000001 * C
  have bp : 0 < B := by unfold B; positivity
  let u₀ := 1 / (4000000 * C)
  have up : 0 < u₀ := by unfold u₀; positivity
  suffices ∃ B > (0 : ℝ), BandEstimate B u₀ by
    obtain ⟨D, hd, bound⟩ := this
    exact ⟨D, hd, u₀, up, bound⟩
  apply band_estimate_of_tests (show 0 < B + 4 * K * B by positivity)
  intro n t L A u hl c ha he hu scale
  have small : 4000000 * C * u ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 4000000 * C)).mp scale
  have unit : u ≤ 1 := by nlinarith only [small, hc, hu]
  let m := ⌈4000000 * C / u⌉₊
  have wide : 4000000 * C ≤ u * m := by
    rw [mul_comm u]
    exact (div_le_iff₀ hu).mp (Nat.le_ceil _)
  have size : u * m ≤ B := by
    have h := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one
      (by positivity : 0 ≤ 4000000 * C / u)) hu
    rw [mul_add, mul_div_cancel₀ _ hu.ne', mul_one] at h
    exact h.le.trans (by unfold B; linarith only [unit, hc])
  have hm : 4 ≤ (m : ℝ) := by nlinarith only [wide, unit, hc, Nat.cast_nonneg (α := ℝ) m]
  have mp : 0 < (m : ℝ) := by linarith only [hm]
  have ap := zero_lt_one.trans_le ha
  let H := K * (m + A * √(m : ℝ) + A ^ 2 / m)
  have nn : 0 ≤ H := by unfold H; positivity
  obtain ⟨cols, rows⟩ := est hl c ha he hm
  have hX : ∀ q, ‖horizontal q‖ = 1 := fun _ => norm_mode ..
  have hY : ∀ q, ‖vertical q‖ = 1 := fun _ => norm_mode ..
  obtain ⟨fi, fnn, fs⟩ := admissible (u := u) (zero_le_one.trans hl) c mp hX
  obtain ⟨gi, gnn, gs⟩ := admissible (u := u) (zero_le_one.trans hl) c mp hY
  refine ⟨m, 4 * H, test t L u m horizontal, test t L u m vertical,
    size.trans (le_add_of_nonneg_right (by positivity)), by positivity,
    budget hu mp ap hk (by linarith only [wide, hc]) size,
    fi, fnn, fs, gi, gnn, gs, ?_, ?_, ?_⟩
  · filter_upwards [cols] with x h
    exact restrict_test (u := u) c mp hX (fun y => (x, y))
      (measurable_const.prodMk measurable_id) (fun _ e => e.2) nn h
  · filter_upwards [rows] with y h
    exact restrict_test (u := u) c mp hY (fun x => (x, y))
      (measurable_id.prodMk measurable_const) (fun _ e => ⟨e.2.2, e.2.1⟩) nn h
  · apply ae_of_all
    intro z hz w
    rw [test, test, indicator_of_mem hz, indicator_of_mem hz]
    exact w.detect c hz hm (kernel_integrable mp z) (kernel_nonneg m z) (kernel_mass mp z)
      (bounds m z) (by positivity) (inv_mul_cancel₀ mp.ne') (kernel_support mp z) hc
      (by rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ mp.ne', one_pow, mul_one]) wide small

end Rigidity

end SquarePacking.SquareCovering
