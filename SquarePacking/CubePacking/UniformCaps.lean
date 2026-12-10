module

public import SquarePacking.CubePacking.SliceGeometry
public import SquarePacking.CubePacking.Caps
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Volumes cut from an intrinsic unit box

The strict lower cap is the distribution function of a sum of independent
uniform coordinates. Iterating the integral of a truncated power gives an
exact formula in arithmetic operations, including when some widths vanish.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.CubePacking.UniformCap

/-- At degree zero the value at the origin is zero, as required by a strict cut. -/
def truncated {R : Type*} [Field R] [LinearOrder R] (n : ℕ) (z : R) : R :=
  if 0 < z then z ^ n else 0

/-- Successive finite differences of a truncated power. Zero widths act as the identity. -/
def formula {R : Type*} [Field R] [LinearOrder R] : List R → ℕ → R → R
  | [], n, z => truncated n z
  | a :: as, n, z =>
    if a = 0 then formula as n z
    else (formula as (n + 1) z - formula as (n + 1) (z - a)) / (a * (n + 1 : ℕ))

private theorem truncated_succ (n : ℕ) (z : ℝ) :
    truncated (n + 1) z = max z 0 ^ (n + 1) := by
  rcases lt_or_ge 0 z with hz | hz
  · simp [truncated, hz, max_eq_left hz.le]
  · simp [truncated, hz.not_gt, max_eq_right hz]

private theorem continuous_formula_succ (as : List ℝ) (n : ℕ) :
    Continuous (formula as (n + 1)) := by
  induction as generalizing n with
  | nil =>
    simp only [formula, funext (truncated_succ n)]
    fun_prop
  | cons a as ih =>
    by_cases ha : a = 0
    · simpa [formula, ha] using ih n
    · simp only [formula, ite_eq_right ha]
      exact ((ih (n + 1)).sub ((ih (n + 1)).comp (continuous_id.sub continuous_const))).div_const _

private theorem integral_truncated (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, truncated n t) = (truncated (n + 1) b - truncated (n + 1) a) / (n + 1 : ℕ) := by
  have hf : truncated n = (Ioi (0 : ℝ)).indicator (fun t => t ^ n) := by
    funext t
    by_cases h : 0 < t <;> simp [truncated, indicator, h]
  rw [hf, intervalIntegral.integral_of_le hab, setIntegral_indicator measurableSet_Ioi,
    truncated_succ, truncated_succ]
  have hset : Ioc a b ∩ Ioi 0 = Ioc (max a 0) b := by
    ext t; simp only [mem_inter_iff, mem_Ioc, mem_Ioi, max_lt_iff]; tauto
  rw [hset]
  rcases le_total 0 b with hb | hb
  · rw [max_eq_left hb, ← intervalIntegral.integral_of_le (max_le hab hb), integral_pow]
    push_cast
    rfl
  · rw [Ioc_eq_empty (hb.trans (le_max_right _ _)).not_gt, max_eq_right hb,
      max_eq_right (hab.trans hb)]
    simp

/-- Integrating in one more positive-width coordinate raises the degree of
the truncated powers and takes their difference at the two endpoints. -/
private theorem integral_formula (as : List ℝ) (n : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    (∫ t in x..y, formula as n t) =
      (formula as (n + 1) y - formula as (n + 1) x) / (n + 1 : ℕ) := by
  induction as generalizing n x y with
  | nil => exact integral_truncated n hxy
  | cons a as ih =>
    by_cases ha : a = 0
    · simpa only [formula, ite_eq_left ha] using ih n hxy
    · simp only [formula, ite_eq_right ha]
      have hc : Continuous fun t : ℝ => formula as (n + 1) (t - a) :=
        (continuous_formula_succ as n).comp (continuous_id.sub continuous_const)
      rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
        ((continuous_formula_succ as n).intervalIntegrable ..)
        (hc.intervalIntegrable ..),
        intervalIntegral.integral_comp_sub_right, ih (n + 1) hxy,
        ih (n + 1) (sub_le_sub_right hxy a)]
      push_cast
      field_simp
      ring

private theorem average_formula {a x : ℝ} (ha : 0 < a) (as : List ℝ) (n : ℕ) :
    (∫ u in (0 : ℝ)..1, formula as n (x - a * u)) = formula (a::as) n x := by
  simp_rw [show ∀ u : ℝ, x - a * u = -a * u + x by intro u; ring]
  rw [intervalIntegral.integral_comp_mul_add _ (neg_ne_zero.mpr ha.ne'), smul_eq_mul]
  simp only [mul_zero, zero_add, mul_one, show - a + x = x - a by ring]
  rw [intervalIntegral.integral_symm, integral_formula as n (by linarith : x - a ≤ x)]
  simp only [formula, ite_eq_right ha.ne']
  push_cast
  field_simp

/-- A strict lower half-space in the intrinsic unit box. -/
def region {d : ℕ} (a : Fin d → ℝ) (z : ℝ) : Set (Fin d → ℝ) :=
  Icc 0 1 ∩ {v | ∑ j, a j * v j < z}

def mass {d : ℕ} (a : Fin d → ℝ) (z : ℝ) := volume.real (region a z)

private theorem measurableSet_region {d} (a : Fin d → ℝ) (z : ℝ) : MeasurableSet (region a z) :=
  measurableSet_Icc.inter (measurableSet_lt (by fun_prop) measurable_const)

private theorem measure_region_le {d} (a : Fin d → ℝ) (z : ℝ) : volume (region a z) ≤ 1 := by
  have h : region a z ⊆ Icc (0 : Fin d → ℝ) 1 := inter_subset_left
  simpa [Real.volume_Icc_pi] using measure_mono (μ := volume) h

theorem mass_mono {d} {a b : Fin d → ℝ} {u v : ℝ} (hab : a ≤ b) (huv : u ≤ v) :
    mass b u ≤ mass a v := by
  apply measureReal_mono _ ((measure_region_le a v).trans_lt (by simp)).ne
  intro p hp
  have smaller := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_right (hab j) (hp.1.1 j)
  exact ⟨hp.1, (smaller.trans_lt hp.2).trans_le huv⟩

private theorem mass_succ {d : ℕ} (a : Fin (d + 1) → ℝ) (z : ℝ) :
    mass a z = ∫ t in (0 : ℝ)..1, mass (Fin.tail a) (z - a 0 * t) := by
  let e := fun p : ℝ × (Fin d → ℝ) => Fin.cons (α := fun _ : Fin (d + 1) => ℝ) p.1 p.2
  have hm : MeasurePreserving e volume volume := by
    convert (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm _ using 1
    funext p
    exact (Fin.insertNth_zero' p.1 p.2).symm
  have fiber (t : ℝ) : Prod.mk t ⁻¹' (e ⁻¹' region a z) =
      if t ∈ Icc 0 1 then region (Fin.tail a) (z - a 0 * t) else ∅ := by
    ext w
    change ((∀ j, 0 ≤ Fin.cons (α := fun _ => ℝ) t w j) ∧
      (∀ j, Fin.cons (α := fun _ => ℝ) t w j ≤ 1)) ∧
      ∑ j, a j * Fin.cons (α := fun _ => ℝ) t w j < z ↔ _
    simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ]
    by_cases ht : t ∈ Icc 0 1
    · simp only [ite_eq_left ht, ht.1, ht.2, true_and]
      change _ ↔ (_ ∧ _) ∧ _
      simp only [Fin.tail, lt_sub_iff_add_lt']
      tauto
    · simp only [ite_eq_right ht, mem_empty_iff_false]
      constructor
      · intro h
        exact ht ⟨h.1.1.1, h.1.2.1⟩
      · exact False.elim
  rw [mass, measureReal_def, ← hm.measure_preimage (measurableSet_region a z).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply ((measurableSet_region a z).preimage hm.measurable)]
  simp_rw [fiber]
  have hfun : (fun t => volume (if t ∈ Icc (0 : ℝ) 1 then
      region (Fin.tail a) (z - a 0 * t) else ∅)) =
      (Icc (0 : ℝ) 1).indicator (fun t => volume (region (Fin.tail a) (z - a 0 * t))) := by
    funext t; by_cases ht : t ∈ Icc (0 : ℝ) 1 <;> simp [ht]
  rw [hfun, lintegral_indicator measurableSet_Icc, intervalIntegral.integral_of_le (by norm_num),
    ← integral_Icc_eq_integral_Ioc, ← integral_toReal]
  · rfl
  · have m : MeasurableSet {p : ℝ × (Fin d → ℝ) | p.2 ∈ region (Fin.tail a) (z - a 0 * p.1)} :=
      (measurableSet_Icc.preimage measurable_snd).inter
        (measurableSet_lt (by fun_prop) (by fun_prop))
    exact (measurable_measure_prodMk_left (ν := volume) m).aemeasurable
  · exact ae_of_all _ fun u => (measure_region_le ..).trans_lt (by simp)

/-- The arithmetic formula evaluates the geometric volume at real widths. -/
theorem mass_eq_formula {d : ℕ} (a : Fin d → ℝ) (ha : 0 ≤ a) (z : ℝ) :
    mass a z = formula (List.ofFn a) 0 z := by
  induction d generalizing z with
  | zero =>
    by_cases hz : 0 < z
    · have he : region a z = univ := by ext p; simp [region, hz, Set.mem_Icc]
      simp [mass, he, formula, truncated, hz, measureReal_def, volume_pi]
    · have he : region a z = ∅ := by ext p; simp [region, hz]
      simp [mass, he, formula, truncated, hz]
  | succ d ih =>
    rw [mass_succ, List.ofFn_succ]
    simp_rw [ih (Fin.tail a) (fun j => ha j.succ)]
    rcases eq_or_lt_of_le (ha 0) with h | h
    · simp [h.symm, formula]
      rfl
    · exact average_formula h _ _

/-- The same executable formula can be evaluated with exact rational numbers. -/
theorem cast_formula (as : List ℚ) (n : ℕ) (z : ℚ) :
    ((formula as n z : ℚ) : ℝ) = formula (as.map (fun x : ℚ => (x : ℝ))) n (z : ℝ) := by
  induction as generalizing n z with
  | nil =>
    by_cases hz : 0 < z <;> simp [formula, truncated, hz, Rat.cast_pos]
  | cons a as ih =>
    by_cases ha : a = 0
    · simp [formula, ha, ih]
    · simp only [formula, List.map_cons, Rat.cast_eq_zero, ite_eq_right ha, Rat.cast_div,
        Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, ih]

/-- Intrinsic coordinates identify the physical cap, at every cutting height,
with a half-space in the unit box. -/
theorem lowerCap_eq_mass (q : UnitCube) (z : ℝ) :
    volume.real (q.lowerCap z) =
      mass q.verticalRow (z - q.center 2 + (∑ j, q.verticalRow j) / 2) := by
  let h : Point3 := fun _ => 1 / 2
  let f := fun p : Point3 => q.coord p + h
  have hf : MeasurePreserving f volume volume :=
    (measurePreserving_add_right volume h).comp q.measurePreserving_coord
  have he : q.lowerCap z =
      f ⁻¹' region q.verticalRow (z - q.center 2 + (∑ j, q.verticalRow j) / 2) := by
    ext p
    have box : p ∈ q.closedTile ↔ f p ∈ Icc 0 1 := by
      rw [UnitCube.mem_closedTile]
      constructor
      · intro hp
        constructor <;> intro j <;>
          dsimp [f, h] <;> linarith [(abs_le.mp (hp j)).1, (abs_le.mp (hp j)).2]
      · intro hp j
        have hlo := hp.1 j
        have hhi := hp.2 j
        change 0 ≤ q.coord p j + 1 / 2 at hlo
        change q.coord p j + 1 / 2 ≤ 1 at hhi
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    have height := q.height_displacement (q.coord p)
    change q.frame.symm (q.frame (p - q.center)) 2 = _ at height
    rw [q.frame.symm_apply_apply] at height
    have sum : ∑ j, q.verticalRow j * f p j =
        (∑ j, q.verticalRow j * q.coord p j) + (∑ j, q.verticalRow j) / 2 := by
      simp [f, h, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, div_eq_mul_inv]
    change (_ ∧ p 2 < z) ↔ (_ ∧ (∑ j, q.verticalRow j * f p j) <
      z - q.center 2 + (∑ j, q.verticalRow j) / 2)
    rw [box, sum]
    change p 2 - q.center 2 = _ at height
    constructor <;> rintro ⟨hbox, hz⟩ <;> exact ⟨hbox, by linarith⟩
  unfold mass
  rw [he, measureReal_def, measureReal_def,
    hf.measure_preimage (measurableSet_region ..).nullMeasurableSet]

/-- The two-dimensional strict cap is exactly the tail appearing in the
projected section formula, even when both coefficients vanish. -/
theorem tail_eq_mass (b c z : ℝ) : uniformTail b c z = mass ![b, c] z := by
  let e : (Fin 2 → ℝ) ≃ᵐ SquarePacking.Point := MeasurableEquiv.finTwoArrow
  have he : e ⁻¹' tailRegion b c z = region ![b, c] z := by
    ext p
    change ((p 0 ∈ Icc 0 1 ∧ p 1 ∈ Icc 0 1) ∧ _) ↔
      (((∀ j, 0 ≤ p j) ∧ (∀ j, p j ≤ 1)) ∧ _)
    simp [Fin.forall_fin_two, Fin.sum_univ_two, Set.mem_Icc, e,
      and_assoc, and_left_comm]
  have h := (volume_preserving_finTwoArrow ℝ).measure_preimage
    (measurableSet_tailRegion b c z).nullMeasurableSet
  change volume (e ⁻¹' _) = _ at h
  exact congrArg ENNReal.toReal (he ▸ h.symm)

end SquarePacking.CubePacking.UniformCap
