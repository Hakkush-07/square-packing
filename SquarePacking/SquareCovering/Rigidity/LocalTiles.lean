module

public import SquarePacking.SquareCovering.Rigidity.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting full tiles and their angle deviations inside a window -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

variable {n : ℕ} {t : Fin n → UnitSquare} {L : ℝ} {f : Point → ℝ}

/-- Charge a weight at most once to the pointwise bound. Every extra
copy costs at most one, regardless of the local multiplicity. -/
private theorem count_at (c : Covers t (rect L L)) (p : Point) (w : Fin n → ℝ)
    (hw : ∀ i, w i ≤ 1) {d : ℝ} (hd : 0 ≤ d)
    (bound : ∀ i, p ∈ (t i).closedTile → w i ≤ d) :
    ∑ i, (t i).closedTile.indicator (fun _ => w i) p ≤ d + excessDensity t L p := by
  let a := min 1 d
  have a0 : 0 ≤ a := le_min zero_le_one hd
  have a1 : a ≤ 1 := min_le_left ..
  have upper (i : Fin n) : (t i).closedTile.indicator (fun _ => w i) p ≤
      a * (t i).closedTile.indicator 1 p := by
    by_cases e : p ∈ (t i).closedTile
    · simp only [indicator_of_mem e, Pi.one_apply, mul_one]
      exact le_min (hw i) (bound i e)
    · simp [e]
  apply (Finset.sum_le_sum fun i _ => upper i).trans
  have eq : (∑ i, (t i).closedTile.indicator 1 p : ℝ) =
      excessDensity t L p + (rect L L).indicator 1 p := by simp [excessDensity]
  have le : (rect L L).indicator (1 : Point → ℝ) p ≤ 1 := by
    by_cases e : p ∈ rect L L <;> simp [e]
  rw [← Finset.mul_sum, eq, mul_add]
  linarith only [mul_le_mul_of_nonneg_left le a0, show a ≤ d from min_le_right ..,
    mul_le_mul_of_nonneg_right a1 (c.density_nonneg p)]

theorem local_weight (c : Covers t (rect L L)) (hl : 0 ≤ L) {U : Set Point}
    {s : Finset (Fin n)} (inside : ∀ i ∈ s, (t i).closedTile ⊆ U)
    (w : Fin n → ℝ) (hw : ∀ i, w i ∈ Icc (0 : ℝ) 1)
    (hi : IntegrableOn f U) (pos : ∀ p, 0 ≤ f p)
    (bound : ∀ p i, p ∈ (t i).closedTile → w i ≤ f p) :
    ∑ i ∈ s, w i ≤ (∫ p in U, f p) + ∫ p in U, excessDensity t L p := by
  let G (i : Fin n) := (t i).closedTile.indicator (fun _ => w i)
  have member (i : Fin n) := (t i).isClosed_closedTile.measurableSet
  have ig (i : Fin n) : IntegrableOn (G i) U :=
    ((integrable_indicator_iff (member i)).mpr (integrableOn_const (by simp))).integrableOn
  have nn (i : Fin n) (p : Point) : 0 ≤ G i p :=
    indicator_nonneg (fun _ _ => (hw i).1) _
  have eq (i : Fin n) (e : i ∈ s) : w i = ∫ p in U, G i p := by
    unfold G
    rw [setIntegral_indicator (member i), inter_eq_self_of_subset_right (inside i e)]
    simp [measureReal_def]
  rw [Finset.sum_congr rfl eq]
  apply (Finset.sum_le_univ_sum_of_nonneg fun i => integral_nonneg (nn i)).trans
  rw [← integral_finsetSum _ (fun i _ => ig i),
    ← integral_add hi (c.integral_density hl).1.integrableOn]
  exact integral_mono (integrable_finsetSum _ (fun i _ => ig i))
    (hi.add (c.integral_density hl).1.integrableOn)
    fun p => count_at c p w (fun i => (hw i).2) (pos p) (bound p)

theorem window_finite (z : Point) (m : ℕ) : volume (window z m) ≠ ⊤ := by
  rw [window, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne

/-- This counts indices, including coincident copies. -/
theorem window_count (c : Covers t (rect L L)) (hl : 0 ≤ L)
    {z : Point} {m : ℕ} (cost : (∫ p in window z m, excessDensity t L p) ≤ 1)
    {s : Finset (Fin n)} (inside : ∀ i ∈ s, (t i).closedTile ⊆ window z m) :
    (s.card : ℝ) ≤ (2 * (m : ℝ)) ^ 2 + 1 := by
  have b := local_weight c hl inside (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
    (integrableOn_const (C := (1 : ℝ)) (window_finite z m))
    (fun _ => zero_le_one) (fun _ _ _ => le_rfl)
  have area : volume.real (window z m) = (2 * (m : ℝ)) ^ 2 := by
    rw [window, Measure.volume_eq_prod, measureReal_prod_prod, span_length, span_length, sq]
  simpa [setIntegral_const, area] using b.trans (add_le_add le_rfl cost)

private theorem unit_sq {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    (a - b) ^ 2 ≤ 1 := by
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (by
    constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2]))

/-- A single orientation at the center works for the entire local Fourier
test. The bound is independent of the radius and the number of tiles. -/
theorem window_angles (h : Control t L f) (hl : 0 ≤ L) (c : Covers t (rect L L))
    {z : Point} {m : ℕ} (hx : Integrable fun y => f (z.1, y))
    (hy : Integrable fun x => f (x, z.2))
    (small : (∫ p in window z m, f p) ≤ 1)
    (cx : 2 * (m : ℝ) * (∫ y in spanAt z.2 m, f (z.1, y)) ≤ 1)
    (cy : 2 * (m : ℝ) * (∫ x in spanAt z.1 m, f (x, z.2)) ≤ 1)
    (cost : (∫ p in window z m, excessDensity t L p) ≤ 1)
    {s : Finset (Fin n)} (inside : ∀ i ∈ s, (t i).closedTile ⊆ window z m) :
    ∑ i ∈ s, ((t i).inclination - meshTilt t L z) ^ 2 ≤ 35 := by
  let D (p : Point) := (meshTilt t L p - meshTilt t L z) ^ 2
  have hi : IntegrableOn D (window z m) :=
    (integrableOn_const (C := (1 : ℝ)) (window_finite z m)).mono'
      (((measurable_meshTilt t L).sub measurable_const).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun p => by
        unfold D
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact unit_sq (meshTilt_range t L p) (meshTilt_range t L z))
  let w (i : Fin n) := ((t i).inclination - meshTilt t L z) ^ 2
  have range (i : Fin n) : w i ∈ Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, unit_sq ⟨(t i).inclination_nonneg, inclination_le_one _⟩ (meshTilt_range t L z)⟩
  have bound (p : Point) (i : Fin n) (e : p ∈ (t i).closedTile) :
      w i ≤ 2 * D p + 2 * f p := by
    let q : UnitSquare := ⟨p, sample t L p⟩
    have err : |(t i).inclination - meshTilt t L p| ≤ f p := by
      have cmp := (abs_inclination_sub_le (t i) q).trans (h.sample_le c hl p e)
      rw [q.inclination_eq_orientationDist] at cmp
      exact cmp
    have low := unit_sq ⟨(t i).inclination_nonneg, inclination_le_one _⟩ (meshTilt_range t L p)
    have le : ((t i).inclination - meshTilt t L p) ^ 2 ≤ f p := by
      rw [← sq_abs, sq]
      exact (mul_le_of_le_one_right (abs_nonneg _) (by
        apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
        simpa only [sq_abs, one_pow] using low)).trans err
    unfold w D
    linarith only [le, sq_nonneg ((t i).inclination - 2 * meshTilt t L p + meshTilt t L z)]
  have total := local_weight c hl inside w range
    ((hi.const_mul 2).add (h.integrable.const_mul 2).integrableOn)
    (fun p => add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (by norm_num) (h.nonneg p))) bound
  simp only [Pi.add_apply] at total
  rw [integral_add (hi.const_mul 2) (h.integrable.const_mul 2).integrableOn,
    integral_const_mul, integral_const_mul] at total
  have osc : (∫ p in window z m, D p) ≤ 16 := window_oscillation h hl c z m hx hy small cx cy
  change ∑ i ∈ s, w i ≤ 35
  linarith only [total, osc, small, cost]

end Rigidity

end SquarePacking.SquareCovering
