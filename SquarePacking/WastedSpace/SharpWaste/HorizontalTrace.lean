module

public import SquarePacking.WastedSpace.SharpWaste.ProfileDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrating the affine error on physical sections

A fixed horizontal trace is a graph over the transverse coordinate of
the vertical profile. Use the absolute error at every point, then
integrate over heights to obtain the estimate on the whole square.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {ι : Type*} {tile : ι → UnitSquare} {M e : ℝ}

theorem horizontal_trace_of_measurable
    (frame : UnitSquare) (cos : 1 / 2 ≤ Real.cos frame.angle)
    (hm : 0 < M) (he : 0 < e) {g : ℝ → ℝ} (ig : IntegrableOn g (spanI (2 * M)))
    (ng : ∀ x, 0 ≤ g x) {c : ℂ}
    (meas : Measurable (affineError tile frame c))
    (point : ∀ p ∈ box frame.center (M / e),
      affineError tile frame c p ≤ g (e * (frame.coord p).1))
    (y : ℝ) (hy : y ∈ Icc (frame.center.2 - M / e) (frame.center.2 + M / e))
    (I : Set ℝ) (hI : I ⊆ Icc (frame.center.1 - M / e) (frame.center.1 + M / e)) :
    e * (∫ x in I, affineError tile frame c (x, y)) ≤ 2 * ∫ x in spanI (2 * M), g x := by
  let a := frame.center.1 - M / e
  let b := frame.center.1 + M / e
  let k := e * Real.cos frame.angle
  let d := e * ((y - frame.center.2) * Real.sin frame.angle -
    frame.center.1 * Real.cos frame.angle)
  have hk : 0 < k := mul_pos he (by linarith)
  have hab : a ≤ b := by unfold a b; linarith [div_pos hm he]
  have eq (x : ℝ) : k * x + d = e * (frame.coord (x, y)).1 := by
    unfold k d UnitSquare.coord
    ring
  have maps : MapsTo (fun x => k * x + d) (Icc a b) (spanI (2 * M)) := by
    intro x hx
    change k * x + d ∈ spanI (2 * M)
    rw [eq x]
    exact (scaled_coord_mem frame he (p := (x, y)) ⟨hx, hy⟩).1
  obtain ⟨ij, cost⟩ := integral_affine_segment_le hab hk maps ig ng
  let f := fun x => affineError tile frame c (x, y)
  have nf (x) : 0 ≤ f x := norm_nonneg _
  have cmp (x) (hx : x ∈ Icc a b) : f x ≤ g (k * x + d) := by
    rw [eq]
    exact point (x, y) ⟨hx, hy⟩
  have mf : Measurable f :=
    meas.comp (measurable_id'.prodMk measurable_const)
  have int : IntegrableOn f (Icc a b) := by
    apply ij.mono' mf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_of_nonneg (nf x)]
    exact cmp x hx
  have step := (setIntegral_mono_set int (ae_of_all _ nf) (Filter.Eventually.of_forall hI)).trans
    (setIntegral_mono_on int ij measurableSet_Icc cmp)
  have eb : e ≤ 2 * k := by unfold k; nlinarith
  calc
    _ ≤ 2 * k * (∫ x in Icc a b, g (k * x + d)) :=
      mul_le_mul eb step (integral_nonneg nf) (by positivity)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left cost (by norm_num)

theorem horizontal_trace_le
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (frame : UnitSquare) (cos : 1 / 2 ≤ Real.cos frame.angle)
    (hm : 0 < M) (he : 0 < e) {g : ℝ → ℝ} (ig : IntegrableOn g (spanI (2 * M)))
    (ng : ∀ x, 0 ≤ g x) {c : ℂ}
    (point : ∀ p ∈ box frame.center (M / e),
      affineError tile frame c p ≤ g (e * (frame.coord p).1))
    (y : ℝ) (hy : y ∈ Icc (frame.center.2 - M / e) (frame.center.2 + M / e))
    (I : Set ℝ) (hI : I ⊆ Icc (frame.center.1 - M / e) (frame.center.1 + M / e)) :
    e * (∫ x in I, affineError tile frame c (x, y)) ≤ 2 * ∫ x in spanI (2 * M), g x :=
  horizontal_trace_of_measurable frame cos hm he ig ng (measurable_affineError hd frame c)
    point y hy I hI

/-- A uniform horizontal trace bound integrates to the two-dimensional
area estimate with no change in the error per unit transverse length. -/
theorem area_of_traces {z : Point} {f : Point → ℝ} {K : ℝ} (hm : 0 < M) (he : 0 < e)
    (hi : IntegrableOn f (box z (M / e)))
    (rows : ∀ y ∈ Icc (z.2 - M / e) (z.2 + M / e),
      e * (∫ x in Icc (z.1 - M / e) (z.1 + M / e), f (x, y)) ≤ K) :
    e ^ 2 * (∫ p in box z (M / e), f p) ≤ 2 * M * K := by
  let I := Icc (z.1 - M / e) (z.1 + M / e)
  let J := Icc (z.2 - M / e) (z.2 + M / e)
  have prod : (volume : Measure Point).restrict (box z (M / e)) =
      (volume.restrict I).prod (volume.restrict J) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]; rfl
  rw [IntegrableOn, prod] at hi
  have ic : IntegrableOn (fun _ => K) J := integrableOn_const measure_Icc_lt_top.ne
  have cmp := setIntegral_mono_on (hi.integral_prod_right.const_mul e) ic
    measurableSet_Icc rows
  rw [integral_const_mul, setIntegral_const, smul_eq_mul,
    show volume.real J = 2 * (M / e) from length_side z.2 (div_nonneg hm.le he.le)] at cmp
  rw [prod, integral_prod_symm _ hi, sq, mul_assoc]
  apply (mul_le_mul_of_nonneg_left cmp he.le).trans_eq
  field_simp

end SquarePacking.WastedSpace.SharpWaste
