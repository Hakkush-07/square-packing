module

public import SquarePacking.SquareCovering.Rigidity.Lines
public import SquarePacking.SquareCovering.Rigidity.Selection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounding large tilts by two line integrals in the same block -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

open Control

variable {n : ℕ} {t : Fin n → UnitSquare} {L T : ℝ} {f : Point → ℝ}

def patch (f : Point → ℝ) (I : Set ℝ) := (Prod.snd ⁻¹' I).indicator f

private theorem patch_integrable (h : Control t L f) {I : Set ℝ} (m : MeasurableSet I) :
    Integrable (patch f I) := h.integrable.indicator (m.preimage measurable_snd)

private theorem patch_row (f : Point → ℝ) (I : Set ℝ) :
    row (patch f I) = I.indicator (row f) := by
  ext y
  by_cases hy : y ∈ I <;> simp [row, patch, Set.indicator, hy]

private theorem patch_col (f : Point → ℝ) {I : Set ℝ} (m : MeasurableSet I) (x : ℝ) :
    col (patch f I) x = ∫ y in I, f (x, y) := by
  rw [← integral_indicator m]
  rfl

/-- The integral of this product over the plane depends only on the
total cost of the block, even if some of its rows are expensive. -/
def charge (f : Point → ℝ) (I : Set ℝ) (p : Point) :=
  4 * col (patch f I) p.1 * row (patch f I) p.2

theorem charge_nonneg (h : Control t L f) (I : Set ℝ) (p : Point) :
    0 ≤ charge f I p := by
  have nn : ∀ q, 0 ≤ patch f I q := indicator_nonneg fun q _ => h.nonneg q
  exact mul_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ => nn _))
    (integral_nonneg fun _ => nn _)

theorem charge_integral (h : Control t L f) {I : Set ℝ} (m : MeasurableSet I) :
    Integrable (charge f I) ∧ (∫ p, charge f I p) = 4 * (∫ y in I, row f y) ^ 2 := by
  have hi : Integrable (patch f I) ((volume : Measure ℝ).prod volume) := patch_integrable h m
  refine ⟨(hi.integral_prod_left.const_mul 4).mul_prod hi.integral_prod_right, ?_⟩
  have eq : (∫ x, col (patch f I) x) = ∫ y, row (patch f I) y :=
    (integral_prod _ hi).symm.trans (integral_prod_symm _ hi)
  unfold charge
  rw [Measure.volume_eq_prod, integral_prod_mul (fun x => 4 * col (patch f I) x)
    (row (patch f I)), integral_const_mul, eq,
    patch_row, integral_indicator m, sq, mul_assoc]

/-- On a block with average row cost at most `T`, any tilt above `2T`
must be paid for locally in its column. Compare all rows with the same
bottom endpoint, then average in the second row. -/
theorem high_tilt (h : Control t L f) (hl : 0 ≤ L) (c : Covers t (rect L L))
    {m : ℕ} (hs : 0 < (m : ℝ)) {j : ℕ}
    (cheap : (∫ y in block m j, row f y) ≤ T * m) :
    ∀ᵐ p : Point, p.2 ∈ block m j → 2 * T < meshTilt t L p →
      meshTilt t L p ^ 2 ≤ charge f (block m j) p := by
  have hi : Integrable f ((volume : Measure ℝ).prod volume) := h.integrable
  have rows := row_bound h hl c
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hi.prod_right_ae,
    Measure.quasiMeasurePreserving_snd.ae rows] with p hx hy hp large
  let I := block (m : ℝ) j
  let a := (j : ℝ) * m
  let v := col (patch f I) p.1
  have diff (y : ℝ) (e : y ∈ I) :
      |meshTilt t L (p.1, a) - meshTilt t L (p.1, y)| ≤ v := by
    unfold v
    rw [patch_col _ (show MeasurableSet I from measurableSet_Ioc)]
    exact on_column h hl c hx a m (Ioc_subset_Icc_self e)
  have low : meshTilt t L p - 2 * v ≤ T := by
    have comp : ∀ᵐ y ∂volume.restrict I, meshTilt t L p - 2 * v ≤ row f y := by
      filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc),
        ae_restrict_of_ae rows] with y e r
      have first : -(v) ≤ meshTilt t L (p.1, a) - meshTilt t L p :=
        (abs_le.mp (diff p.2 hp)).1
      linarith only [first, (abs_le.mp (diff y e)).2, r p.1]
    have bound := integral_mono_ae
      (integrableOn_const (C := meshTilt t L p - 2 * v) measure_Ioc_lt_top.ne)
      h.rows.1.integrableOn comp
    have mass := block_mass hs j
    unfold block at mass
    rw [setIntegral_const, smul_eq_mul, mass] at bound
    exact le_of_mul_le_mul_left (bound.trans (by rw [mul_comm (m : ℝ)]; exact cheap)) hs
  have rhs : meshTilt t L p ≤ row (patch f I) p.2 := by
    rw [patch_row, indicator_of_mem hp]
    exact hy p.1
  have lhs : meshTilt t L p ≤ 4 * v := by linarith only [low, large]
  have nn := (meshTilt_range t L p).1
  exact (sq _).le.trans (mul_le_mul lhs rhs nn (nn.trans lhs))

end Rigidity

end SquarePacking.SquareCovering
