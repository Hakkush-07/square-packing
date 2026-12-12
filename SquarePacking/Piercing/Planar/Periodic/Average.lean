module

public import SquarePacking.Piercing.Density
import Mathlib.Tactic.Finiteness

/-! # Averaging the Euler inequality over translations

For fixed orientation the regions U, V and W consist of square centres
capturing a vertex, an edge or a triangle. Count all periodic translates
of the centre in each region. Integrating over a fundamental cell gives
the area of the region, including for a cell with a nontrivial boundary.
Each edge occurs once on each of its incident triangles.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking MeasureTheory
open scoped ENNReal

/-- Number of translates of t lying in W. The extended nonnegative reals
allow integration without pointwise finiteness assumptions. -/
def count (P : PeriodicCover 2) (W : Set (Point 2)) (t : Point 2) : ℝ≥0∞ :=
  ∑' v : P.periods, W.indicator (fun _ => (1 : ℝ≥0∞)) (v.val + t)

/-- Twice the Euler inequality k − 1 ≥ e − m at every translation.
The edge count uses all three incidences of each face. -/
def EulerAt (P : PeriodicCover 2) {n m : ℕ} (U : Fin n → Set (Point 2))
    (V : Fin m → Fin 3 → Set (Point 2)) (W : Fin m → Set (Point 2)) : Prop :=
  ∀ t, 2 + (∑ i, ∑ j, count P (V i j) t) ≤
    2 * (∑ k, count P (U k) t) + 2 * (∑ i, count P (W i) t)

private theorem measurable_shift (v : Point 2) {W : Set (Point 2)} (hw : MeasurableSet W) :
    Measurable fun t => W.indicator (fun _ => (1 : ℝ≥0∞)) (v + t) :=
  (measurable_const.indicator hw).comp (measurable_const.add measurable_id)

theorem measurable_count (P : PeriodicCover 2) {W : Set (Point 2)} (hw : MeasurableSet W) :
    Measurable (count P W) := by
  let := P.countable
  exact Measurable.tsum (fun v : P.periods => measurable_shift v.val hw)

theorem integral_count (P : PeriodicCover 2) {W : Set (Point 2)} (hw : MeasurableSet W) :
    (∫⁻ t in P.cell, count P W t) = volume W := by
  let := P.countable
  let f := W.indicator (fun _ => (1 : ℝ≥0∞))
  calc
    _ = ∑' v : P.periods, ∫⁻ t in P.cell, f (v.val + t) :=
      lintegral_tsum fun v : P.periods => (measurable_shift v.val hw).aemeasurable
    _ = ∫⁻ t, f t := (P.fundamental.lintegral_eq_tsum'' f).symm
    _ = _ := by unfold f; rw [lintegral_indicator_const hw, one_mul]

private theorem integral_family {ι : Type*} [Fintype ι] (P : PeriodicCover 2)
    (U : ι → Set (Point 2)) (hu : ∀ k, MeasurableSet (U k)) :
    (∫⁻ t in P.cell, ∑ k, count P (U k) t) = ∑ k, volume (U k) := by
  rw [lintegral_finsetSum _ (fun k _ => measurable_count P (hu k))]
  exact Finset.sum_congr rfl fun k _ => integral_count P (hu k)

variable {P : PeriodicCover 2} {n m : ℕ} {U : Fin n → Set (Point 2)}
  {V : Fin m → Fin 3 → Set (Point 2)} {W : Fin m → Set (Point 2)}

private theorem integrated_euler (hu : ∀ k, MeasurableSet (U k) ∧ volume (U k) = 1)
    (hv : ∀ i j, MeasurableSet (V i j)) (hw : ∀ i, MeasurableSet (W i)) (he : EulerAt P U V W) :
    2 * volume P.cell + (∑ i, ∑ j, volume (V i j)) ≤
      2 * (n : ℝ≥0∞) + 2 * ∑ i, volume (W i) := by
  have mu : Measurable (fun t => ∑ k, count P (U k) t) :=
    Finset.measurable_sum _ (fun k _ => measurable_count P (hu k).1)
  have mv (i) : Measurable (fun t => ∑ j, count P (V i j) t) :=
    Finset.measurable_sum _ (fun j _ => measurable_count P (hv i j))
  have mw : Measurable (fun t => ∑ i, count P (W i) t) :=
    Finset.measurable_sum _ (fun i _ => measurable_count P (hw i))
  have eu : (∫⁻ t in P.cell, ∑ k, count P (U k) t) = n := by
    rw [integral_family P U (fun k => (hu k).1)]
    simp [fun k => (hu k).2]
  have ev : (∫⁻ t in P.cell, ∑ i, ∑ j, count P (V i j) t) = ∑ i, ∑ j, volume (V i j) := by
    rw [lintegral_finsetSum _ (fun i _ => mv i)]
    exact Finset.sum_congr rfl fun i _ => integral_family P (V i) (hv i)
  calc
    _ = ∫⁻ t in P.cell, 2 + (∑ i, ∑ j, count P (V i j) t) := by
      rw [lintegral_add_left measurable_const, setLIntegral_const, ev]
    _ ≤ ∫⁻ t in P.cell, 2 * (∑ k, count P (U k) t) + 2 * (∑ i, count P (W i) t) :=
      lintegral_mono he
    _ = _ := by
      have mu₂ : Measurable (fun t => 2 * ∑ k, count P (U k) t) := measurable_const.mul mu
      rw [lintegral_add_left mu₂, lintegral_const_mul _ mu,
        lintegral_const_mul _ mw, eu, integral_family P W hw]

/-- The area inequality at one orientation, before averaging over rotations. -/
theorem average_euler (hu : ∀ k, MeasurableSet (U k) ∧ volume (U k) = 1)
    (hv : ∀ i j, MeasurableSet (V i j) ∧ volume (V i j) < ⊤)
    (hw : ∀ i, MeasurableSet (W i) ∧ volume (W i) < ⊤) (he : EulerAt P U V W) :
    (∑ i, ((∑ j, volume.real (V i j)) - 2 * volume.real (W i))) ≤
      2 * ((n : ℝ) - (volume P.cell).toReal) := by
  have h := integrated_euler hu (fun i j => (hv i j).1) (fun i => (hw i).1) he
  have hs (i) : (∑ j, volume (V i j)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun j _ => (hv i j).2.ne)
  have hv' : (∑ i, ∑ j, volume (V i j)) ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun i _ => hs i)
  have hw' : (∑ i, volume (W i)) ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun i _ => (hw i).2.ne)
  have hf := P.finite
  have hreal := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_add (by finiteness) hv', ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_sum (fun i _ => hs i), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_sum (fun i _ => (hw i).2.ne)] at hreal
  have convert_edge (i) : (∑ j, volume (V i j)).toReal = ∑ j, (volume (V i j)).toReal :=
    ENNReal.toReal_sum (fun j _ => (hv i j).2.ne)
  simp only [convert_edge, ENNReal.toReal_ofNat, ENNReal.toReal_natCast] at hreal
  simp only [measureReal_def, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith only [hreal]

end SquarePacking.Piercing.Planar
