module

public import SquarePacking.Deficiency.PhysicalWindows.Cells
public import SquarePacking.Deficiency.PhysicalWindows.Interlace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Averaging both offsets without a choice of measurable slabs -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.PhysicalWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope

variable {U H : ℝ} {q : ℕ}

def area (U H : ℝ) := ENNReal.ofReal U * ENNReal.ofReal H

def grid (U H D : ℝ) (q : ℕ) (f : Point → ℝ≥0∞) (a : ℤ × ℤ) (z : Point) :=
  ∑ i : Fin q, f (node U H (shift D i) a z)

theorem integral_grid (pu : 0 < U) (ph : 0 < H) (D : ℝ)
    {f : Point → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ z in cell U H, ∑' a, grid U H D q f a z) = q * ∫⁻ z, f z := by
  let F := fun (a : ℤ × ℤ) (i : Fin q) (z : Point) => f (node U H (shift D i) a z)
  let μ := volume.restrict (cell U H)
  have meas (a) (i) : Measurable (F a i) := mf.comp (node_measurable ..)
  have mg (a) : Measurable (grid U H D q f a) := Finset.measurable_fun_sum _
    (fun i _ => meas a i)
  have eq (a) : (∫⁻ z, grid U H D q f a z ∂μ) = ∑' i, ∫⁻ z, F a i z ∂μ := by
    rw [tsum_fintype]
    exact lintegral_finsetSum _ (fun i _ => meas a i)
  rw [lintegral_tsum (f := grid U H D q f) (fun a => (mg a).aemeasurable)]
  change (∑' a, ∫⁻ z, grid U H D q f a z ∂μ) = _
  simp_rw [eq]
  rw [tsum_comm, tsum_fintype]
  have each (i : Fin q) : (∑' a, ∫⁻ z, F a i z ∂μ) = ∫⁻ z, f z := by
    rw [← lintegral_tsum (f := fun a => F a i) (fun a => (meas a i).aemeasurable)]
    exact lattice_integral pu ph _ mf
  simp only [each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem average_grid (pu : 0 < U) (ph : 0 < H) {D : ℝ} (pq : 0 < q)
    {f : Point → ℝ≥0∞} (mf : Measurable f) {X A E : ℝ≥0∞}
    (bound : ∀ (z : Point) (I : Finset (ℤ × ℤ)),
      q * X + (∑ a ∈ I, grid U H D q f a z) ≤ q * A + E) :
    X + (∫⁻ z, f z) / area U H ≤ A + E / q := by
  have check (z : Point) : q * X + (∑' a, grid U H D q f a z) ≤ q * A + E := by
    rw [tsum_eq_iSup_sum, ENNReal.add_iSup]
    exact iSup_le (bound z)
  have main := lintegral_mono (μ := volume.restrict (cell U H)) check
  rw [lintegral_add_left measurable_const, integral_grid pu ph D mf,
    setLIntegral_const, setLIntegral_const, cell_mass] at main
  have nz : area U H ≠ 0 := by unfold area; positivity
  have fin : area U H ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have n : (q : ℝ≥0∞) ≠ 0 := by positivity
  have t : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  apply (ENNReal.mul_le_mul_iff_left nz fin).mp
  apply (ENNReal.mul_le_mul_iff_right n t).mp
  rw [add_mul, ENNReal.div_mul_cancel nz fin, mul_add, ← mul_assoc _ (_ + _),
    mul_add, ENNReal.mul_div_cancel n t, ← mul_assoc]
  exact main

end SquarePacking.Deficiency.PhysicalWindows
