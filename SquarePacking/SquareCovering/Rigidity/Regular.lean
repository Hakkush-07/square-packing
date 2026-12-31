module

public import SquarePacking.SquareCovering.Rigidity.WindowAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local angle and multiplicity estimates outside a set of controlled area -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

variable {n : ℕ} {t : Fin n → UnitSquare} {L : ℝ} {f : Point → ℝ}

/-- The data needed for a local diagonal-frequency test. All tiles in
the window are compared with the same sampled inclination. -/
structure WindowBounds (t : Fin n → UnitSquare) (L : ℝ) (z : Point) (m : ℕ) : Prop where
  excess : (∫ p in window z m, excessDensity t L p) ≤ 1
  deviation : (∫ p in window z m, (meshTilt t L p - meshTilt t L z) ^ 2) ≤ 16
  count : ∀ s : Finset (Fin n), (∀ i ∈ s, (t i).closedTile ⊆ window z m) →
    (s.card : ℝ) ≤ (2 * (m : ℝ)) ^ 2 + 1
  angles : ∀ s : Finset (Fin n), (∀ i ∈ s, (t i).closedTile ⊆ window z m) →
    ∑ i ∈ s, ((t i).inclination - meshTilt t L z) ^ 2 ≤ 35

/-- Charge both center lines and both area integrals. The cost is
quadratic in the radius, so at radius `O(1/u)` the discarded part
contributes only `O(E)` to the band estimate. -/
theorem regular_windows (h : Control t L f) (hl : 0 ≤ L) (c : Covers t (rect L L)) (m : ℕ) :
    ∃ r : Point → ℝ, Integrable r ∧ (∀ z, 0 ≤ r z) ∧
      (∫ z, r z) = (2 * (m : ℝ)) ^ 2 * (3 * (∫ p, f p) + (n - L ^ 2)) ∧
      ∀ᵐ z : Point, r z < 1 → WindowBounds t L z m := by
  let A (z : Point) := ∫ p in window z m, f p
  let D (z : Point) := ∫ p in window z m, excessDensity t L p
  let X (z : Point) := ∫ y in spanAt z.2 m, f (z.1, y)
  let Y (z : Point) := ∫ x in spanAt z.1 m, f (x, z.2)
  let r (z : Point) := A z + D z + 2 * (m : ℝ) * X z + 2 * (m : ℝ) * Y z
  have d := c.integral_density hl
  have a := window_average h.integrable m
  have e := window_average d.1 m
  have x := vertical_average h.integrable m
  have y := horizontal_average h.integrable m
  have ia : Integrable A := a.1
  have id' : Integrable D := e.1
  have ix : Integrable X := x.1
  have iy : Integrable Y := y.1
  have pa (z) : 0 ≤ A z := integral_nonneg h.nonneg
  have pd (z) : 0 ≤ D z := integral_nonneg c.density_nonneg
  have px (z) : 0 ≤ 2 * (m : ℝ) * X z :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => h.nonneg _)
  have py (z) : 0 ≤ 2 * (m : ℝ) * Y z :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => h.nonneg _)
  refine ⟨r, ((ia.add id').add (ix.const_mul _)).add (iy.const_mul _),
    fun z => add_nonneg (add_nonneg (add_nonneg (pa z) (pd z)) (px z)) (py z), ?_, ?_⟩
  · unfold r
    have i₁ : Integrable (fun z => A z + D z) := ia.add id'
    have i₂ : Integrable (fun z => A z + D z + 2 * (m : ℝ) * X z) := i₁.add (ix.const_mul _)
    rw [integral_add i₂ (iy.const_mul _), integral_add i₁ (ix.const_mul _)]
    rw [integral_add ia id', integral_const_mul, integral_const_mul]
    unfold A D X Y
    rw [a.2, e.2, x.2, y.2, d.2.1]
    ring
  · have hi : Integrable f ((volume : Measure ℝ).prod volume) := h.integrable
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hi.prod_right_ae,
      Measure.quasiMeasurePreserving_snd.ae hi.prod_left_ae] with z hx hy good
    unfold r at good
    have small : A z ≤ 1 := by linarith only [good, pd z, px z, py z]
    have cost : D z ≤ 1 := by linarith only [good, pa z, px z, py z]
    have cx : 2 * (m : ℝ) * X z ≤ 1 := by linarith only [good, pa z, pd z, py z]
    have cy : 2 * (m : ℝ) * Y z ≤ 1 := by linarith only [good, pa z, pd z, px z]
    exact ⟨cost, window_oscillation h hl c z m hx hy small cx cy,
      fun _ inside => window_count c hl cost inside,
      fun _ inside => window_angles h hl c hx hy small cx cy cost inside⟩

end Rigidity

end SquarePacking.SquareCovering
