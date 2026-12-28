module

public import SquarePacking.WastedSpace.SharpWaste.Poincare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Testing the square estimate on a whole unit tile

If a unit tile is contained in the large square, the integral of the
absolute deviation over that tile is at most the square root of the
square's second moment. The resulting estimate has no side-length factor.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

/-- Cauchy–Schwarz on a set of area one, by expanding a nonnegative square. -/
private theorem integral_sq_on_tile (q : UnitSquare) {g : Point → ℝ} (hg : Continuous g) :
    (∫ p in q.closedTile, g p) ^ 2 ≤ ∫ p in q.closedTile, g p ^ 2 := by
  let m := ∫ p in q.closedTile, g p
  have h (p : Point) : (2 * m) * g p ≤ g p ^ 2 + m ^ 2 := by nlinarith [sq_nonneg (g p - m)]
  have ig : IntegrableOn g q.closedTile :=
    hg.continuousOn.integrableOn_compact q.isCompact_closedTile
  have isq : IntegrableOn (fun p => g p ^ 2) q.closedTile :=
    (hg.pow 2).continuousOn.integrableOn_compact q.isCompact_closedTile
  have ic : IntegrableOn (fun _ => m ^ 2) q.closedTile :=
    integrableOn_const q.isCompact_closedTile.measure_ne_top
  have cmp := integral_mono (ig.const_mul (2 * m)) (isq.add ic) h
  simp only [Pi.add_apply] at cmp
  rw [integral_const_mul, integral_add isq ic, setIntegral_const,
    measureReal_def, q.volume_closedTile, ENNReal.toReal_one, one_smul] at cmp
  unfold m at cmp
  linarith

/-- Every tile in the box can be tested against the *same* reference mean. -/
theorem tile_deviation_le_variation {f : Point → ℝ} (hf : ContDiff ℝ 1 f)
    {z : Point} {r : ℝ} (hr : 0 < r) (q : UnitSquare) (inside : q.closedTile ⊆ box z r) :
    (∫ p in q.closedTile, |f p - boxMean z r f|) ≤ boxVariation z r f := by
  let g (p : Point) := f p - boxMean z r f
  have hg : Continuous g := hf.continuous.sub continuous_const
  have tile := integral_sq_on_tile q hg.abs
  change (∫ p in q.closedTile, |g p|) ^ 2 ≤ ∫ p in q.closedTile, |g p| ^ 2 at tile
  simp only [sq_abs] at tile
  have mono : (∫ p in q.closedTile, (g p) ^ 2) ≤ ∫ p in box z r, (g p) ^ 2 :=
    setIntegral_mono_set (integrableOn_box (hg.pow 2) z r) (ae_of_all _ fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall inside)
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (boxVariation_nonneg ..)
    ((tile.trans mono).trans (box_poincare z hr hf).2)

/-- A field and its tilewise approximation share the same cost density.
The discrepancy costs one copy of its integral, the two derivatives one each. -/
theorem tile_mean_error {f w : Point → ℝ} (hf : ContDiff ℝ 1 f)
    {z : Point} {r : ℝ} (hr : 0 < r) (hw : IntegrableOn w (box z r))
    (hn : ∀ p, 0 ≤ w p) (grad : ∀ p ∈ box z r, ‖fderiv ℝ f p‖ ≤ w p)
    (q : UnitSquare) (inside : q.closedTile ⊆ box z r)
    {a : ℝ} (approx : ∀ p ∈ q.closedTile, |f p - a| ≤ w p) :
    |a - boxMean z r f| ≤ 3 * ∫ p in box z r, w p := by
  let b := boxMean z r f
  have ic : IntegrableOn (fun _ => |a - b|) q.closedTile :=
    integrableOn_const q.isCompact_closedTile.measure_ne_top
  have idiff : IntegrableOn (fun p => |f p - b|) q.closedTile :=
    (hf.continuous.sub continuous_const).abs.continuousOn.integrableOn_compact
      q.isCompact_closedTile
  have pt (p : Point) (hp : p ∈ q.closedTile) : |a - b| ≤ w p + |f p - b| := by
    have h := approx p hp
    rw [abs_sub_comm] at h
    exact (abs_sub_le a (f p) b).trans (add_le_add h le_rfl)
  have cmp := setIntegral_mono_on ic ((hw.mono_set inside).add idiff)
    q.isClosed_closedTile.measurableSet pt
  simp only [Pi.add_apply] at cmp
  rw [setIntegral_const, measureReal_def, q.volume_closedTile, ENNReal.toReal_one, one_smul,
    integral_add (hw.mono_set inside) idiff] at cmp
  have h₁ := setIntegral_mono_set hw (ae_of_all _ hn) (Filter.Eventually.of_forall inside)
  have h₂ := (tile_deviation_le_variation hf hr q inside).trans (boxVariation_le hf hw grad)
  exact (cmp.trans (add_le_add h₁ h₂)).trans_eq (by ring)

end SquarePacking.WastedSpace.SharpWaste
