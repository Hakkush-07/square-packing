module

public import SquarePacking.Geometry.OrientationEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Oscillation on a square from row and column bounds

Use the two orders of travel between points in a square. Averaging the
two bounds gives one majorant per coordinate. Their product controls
the square of the deviation from the mean.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

/-- Closed square of half-side `r` about `z`. -/
def box (z : Point) (r : ℝ) : Set Point :=
  Icc (z.1 - r) (z.1 + r) ×ˢ Icc (z.2 - r) (z.2 + r)

theorem compact_box (z : Point) (r : ℝ) : IsCompact (box z r) :=
  isCompact_Icc.prod isCompact_Icc

theorem measurableSet_box (z : Point) (r : ℝ) : MeasurableSet (box z r) :=
  (compact_box z r).measurableSet

theorem box_mono (z : Point) {r s : ℝ} (h : r ≤ s) : box z r ⊆ box z s :=
  prod_mono (Icc_subset_Icc (by linarith) (by linarith))
    (Icc_subset_Icc (by linarith) (by linarith))

theorem integrableOn_box {h : Point → ℝ} (hh : Continuous h) (z : Point) (r : ℝ) :
    IntegrableOn h (box z r) := hh.continuousOn.integrableOn_compact (compact_box z r)

theorem length_side (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Icc (x - r) (x + r)) = 2 * r := by
  rw [Real.volume_real_Icc, max_eq_left (by linarith)]
  ring

theorem area_box (z : Point) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (box z r) = (2 * r) ^ 2 := by
  rw [box, Measure.volume_eq_prod, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, length_side _ hr, length_side _ hr, sq]

/-- Spatial mean over the square. -/
def boxMean (z : Point) (r : ℝ) (h : Point → ℝ) : ℝ :=
  (∫ p in box z r, h p) / (2 * r) ^ 2

variable {z : Point} {r : ℝ}

private theorem mean_comparison (hr : 0 < r) {f g : Point → ℝ} (hf : Continuous f)
    (hg : IntegrableOn g (box z r)) {a b v : ℝ}
    (mass : (∫ p in box z r, g p) = 2 * r * b)
    (cmp : ∀ p ∈ box z r, |v - f p| ≤ a + g p) :
    |v - boxMean z r f| ≤ a + b / (2 * r) := by
  have hc (t : ℝ) : IntegrableOn (fun _ : Point => t) (box z r) :=
    integrableOn_box continuous_const z r
  have hm := setIntegral_mono_on (integrableOn_box (continuous_const.sub hf).abs z r)
    ((hc a).add hg) (measurableSet_box z r) cmp
  have h := (abs_integral_le_integral_abs (f := fun p => v - f p)).trans hm
  simp only [Pi.add_apply] at h
  rw [integral_sub (hc v) (integrableOn_box hf z r), integral_add (hc a) hg,
    setIntegral_const, setIntegral_const, mass, area_box z hr.le, smul_eq_mul, smul_eq_mul] at h
  have hp : 0 < (2 * r) ^ 2 := by positivity
  rw [boxMean, ← mul_div_cancel_left₀ v hp.ne', ← sub_div, abs_div, abs_of_pos hp,
    div_le_iff₀ hp]
  apply h.trans_eq
  field_simp

/-- The argument uses only a bound for travelling first along the row
of the first point and then along the column of the second. -/
theorem oscillation_of_slices (hr : 0 < r) {f : Point → ℝ} (hf : Continuous f)
    {A B : ℝ → ℝ} (ha : IntegrableOn A (Icc (z.2 - r) (z.2 + r)))
    (hb : IntegrableOn B (Icc (z.1 - r) (z.1 + r)))
    (cmp : ∀ p ∈ box z r, ∀ q ∈ box z r, |f p - f q| ≤ A p.2 + B q.1) :
    let V := (∫ y in Icc (z.2 - r) (z.2 + r), A y) +
      (∫ x in Icc (z.1 - r) (z.1 + r), B x)
    (∫ p in box z r, |f p - boxMean z r f|) ≤ 2 * r * V ∧
    (∫ p in box z r, (f p - boxMean z r f) ^ 2) ≤ V ^ 2 := by
  intro V
  let I := Icc (z.1 - r) (z.1 + r)
  let J := Icc (z.2 - r) (z.2 + r)
  let a := ∫ y in J, A y
  let b := ∫ x in I, B x
  let Y (y) := A y + b / (2 * r)
  let X (x) := B x + a / (2 * r)
  have li : volume.real I = 2 * r := length_side _ hr.le
  have lj : volume.real J = 2 * r := length_side _ hr.le
  have product : (volume : Measure Point).restrict (box z r) =
      (volume.restrict I).prod (volume.restrict J) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]; rfl
  have row {g : ℝ → ℝ} (hg : IntegrableOn g J) :
      IntegrableOn (fun p : Point => g p.2) (box z r) ∧
      (∫ p in box z r, g p.2) = 2 * r * ∫ y in J, g y := by
    rw [IntegrableOn, product]
    have h := hg.comp_snd (volume.restrict I)
    refine ⟨h, ?_⟩
    rw [integral_prod _ h]
    dsimp only
    rw [setIntegral_const, li, smul_eq_mul]
  have col : IntegrableOn (fun p : Point => B p.1) (box z r) ∧
      (∫ p in box z r, B p.1) = 2 * r * b := by
    rw [IntegrableOn, product]
    have h := hb.comp_fst (volume.restrict J)
    refine ⟨h, ?_⟩
    rw [integral_prod_symm _ h]
    dsimp only
    rw [setIntegral_const, lj, smul_eq_mul]
  have boundY (p) (hp : p ∈ box z r) : |f p - boxMean z r f| ≤ Y p.2 :=
    mean_comparison hr hf col.1 col.2 (cmp p hp)
  have boundX (p) (hp : p ∈ box z r) : |f p - boxMean z r f| ≤ X p.1 := by
    apply mean_comparison hr hf (row ha).1 (row ha).2
    intro q hq
    rw [abs_sub_comm, add_comm]
    exact cmp q hq p hp
  have cx : IntegrableOn (fun _ => a / (2 * r)) I := integrableOn_const measure_Icc_lt_top.ne
  have cy : IntegrableOn (fun _ => b / (2 * r)) J := integrableOn_const measure_Icc_lt_top.ne
  have ix : IntegrableOn X I := hb.add cx
  have iy : IntegrableOn Y J := ha.add cy
  have mx : ∫ x in I, X x = V := by
    unfold X
    rw [integral_add hb cx, setIntegral_const, li, smul_eq_mul,
      mul_div_cancel₀ _ (by positivity : 2 * r ≠ 0), add_comm]
  have my : ∫ y in J, Y y = V := by
    unfold Y
    rw [integral_add ha cy, setIntegral_const, lj, smul_eq_mul,
      mul_div_cancel₀ _ (by positivity : 2 * r ≠ 0)]
  have ic := hf.sub (continuous_const (y := boxMean z r f))
  constructor
  · apply (setIntegral_mono_on (integrableOn_box ic.abs z r) (row iy).1
      (measurableSet_box z r) boundY).trans_eq
    rw [(row iy).2, my]
  · have ip : IntegrableOn (fun p : Point => X p.1 * Y p.2) (box z r) := by
      rw [IntegrableOn, product]
      exact ix.mul_prod iy
    apply (setIntegral_mono_on (integrableOn_box (ic.pow 2) z r) ip
      (measurableSet_box z r) ?_).trans_eq
    · rw [product, integral_prod_mul X Y, mx, my, sq]
    · intro p hp
      change (f p - boxMean z r f) ^ 2 ≤ X p.1 * Y p.2
      rw [← sq_abs, sq]
      exact mul_le_mul (boundX p hp) (boundY p hp) (abs_nonneg _)
        ((abs_nonneg _).trans (boundX p hp))

end SquarePacking.WastedSpace.SharpWaste
