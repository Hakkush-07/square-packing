module

public import SquarePacking.SquareCovering.Lower.Segment
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrating the stripe estimate over a rotated tile -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Stripe

variable {r : ℝ} {ψ : ℝ → ℝ} {M : ℝ≥0}

def test (r : ℝ) (ψ : ℝ → ℝ) (p : Point) := weight r p.1 * ψ p.2

theorem measurable_test (r : ℝ) (h : Continuous ψ) : Measurable (test r ψ) :=
  ((measurable r).comp measurable_fst).mul (h.measurable.comp measurable_snd)

theorem test_range (hr : 0 < r) (b : ∀ y, ψ y ∈ Icc (0 : ℝ) 1) (p : Point) :
    test r ψ p ∈ Icc (0 : ℝ) r⁻¹ :=
  ⟨mul_nonneg (range hr _).1 (b _).1,
    (mul_le_of_le_one_right (range hr _).1 (b _).2).trans (range hr _).2⟩

theorem on_tile {g : Point → ℝ} {B : ℝ} (q : UnitSquare) (m : Measurable g)
    (bd : ∀ p, g p ∈ Icc (0 : ℝ) B) : IntegrableOn g q.closedTile :=
  IntegrableOn.of_bound (by simp) m.aestronglyMeasurable B (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (bd x).1]
    exact (bd x).2)

/-- Change to intrinsic coordinates, taking the near-horizontal coordinate
as the inner integral. The test can have jumps at the edges of stripes. -/
private theorem frame {g : Point → ℝ} {B : ℝ} (q : UnitSquare) (m : Measurable g)
    (bd : ∀ p, g p ∈ Icc (0 : ℝ) B) :
    let avg y := ∫ x in unitInterval, g (q.canonical.verticalLine x y)
    IntegrableOn avg unitInterval ∧
      (∫ p in q.closedTile, g p) = ∫ y in unitInterval, avg y := by
  let X (z : Point) := q.canonical.verticalLine z.1 z.2
  have mx : Continuous X := by unfold X UnitSquare.verticalLine; fun_prop
  let μ := (volume : Measure ℝ).restrict unitInterval
  have hi : Integrable (g ∘ X) (μ.prod μ) := by
    unfold μ
    rw [Measure.prod_restrict]
    apply IntegrableOn.of_bound (by simp [Measure.prod_prod, unit_mass])
      (m.comp mx.measurable).aestronglyMeasurable B
    exact ae_of_all _ fun x => by
      rw [Function.comp_apply, Real.norm_of_nonneg (bd _).1]
      exact (bd _).2
  have eq := q.canonical.measurePreserving_coord.setIntegral_preimage_emb
    (q.canonical.continuous_coord.measurable.measurableEmbedding q.canonical.coord_injective)
    (g ∘ X) (unitInterval ×ˢ unitInterval)
  simp only [Function.comp_apply, X, UnitSquare.verticalLine_coord] at eq
  refine ⟨hi.integral_prod_right, ?_⟩
  have h : (∫ p in q.canonical.closedTile, g p) =
      ∫ z in unitInterval ×ˢ unitInterval, (g ∘ X) z := eq
  rw [UnitSquare.closedTile_canonical] at h
  rw [h, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hi]
  rfl

theorem tile_fee (hr : 0 < r) (h : r ≤ 1) (lip : LipschitzWith M ψ)
    (b : ∀ y, ψ y ∈ Icc (0 : ℝ) 1) (q : UnitSquare) :
    (∫ p in q.closedTile, test r ψ p) ≤
      (1 + fee q.inclination) * (∫ p in q.closedTile, ψ p.2) +
        2 * (1 - r) * (M * q.inclination) := by
  let g (p : Point) := ψ p.2
  have mg : Measurable g := lip.continuous.measurable.comp measurable_snd
  obtain ⟨iw, ew⟩ := frame q (measurable_test r lip.continuous) (test_range hr b)
  obtain ⟨ig, eg⟩ := frame q mg (fun p => b p.2)
  let A := 1 + fee q.inclination
  let e := 2 * (1 - r) * (M * q.inclination)
  have each (y : ℝ) :
      (∫ x in unitInterval, test r ψ (q.canonical.verticalLine x y)) ≤
        A * (∫ x in unitInterval, g (q.canonical.verticalLine x y)) + e := by
    let u (x : ℝ) := ψ (q.canonical.verticalLine x y).2
    let d := q.center.1 - y * Real.sin q.signedAngle
    have eq (x : ℝ) : test r ψ (q.canonical.verticalLine x y) =
        weight r (Real.cos q.signedAngle * x + d) * u x := by
      unfold test u
      congr 2
      unfold UnitSquare.canonical UnitSquare.verticalLine d
      dsimp
      ring
    simp_rw [eq]
    apply weighted_segment_fee hr h q d (lip.continuous.comp (by
      unfold UnitSquare.verticalLine; fun_prop)) (fun _ => (b _).1)
      (mul_nonneg (by positivity) q.inclination_nonneg)
    intro x hx z hz
    have cmp := lip.dist_le_mul (q.canonical.verticalLine x y).2 (q.canonical.verticalLine z y).2
    rw [Real.dist_eq, Real.dist_eq] at cmp
    apply (le_abs_self _).trans (cmp.trans (mul_le_mul_of_nonneg_left _ (by positivity)))
    have dx : |x - z| ≤ 1 := abs_le.mpr (by constructor <;>
      linarith only [hx.1, hx.2, hz.1, hz.2])
    rw [show (q.canonical.verticalLine x y).2 - (q.canonical.verticalLine z y).2 =
      (x - z) * Real.sin q.signedAngle by
        simp [UnitSquare.verticalLine, UnitSquare.canonical, sub_mul], abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) dx).trans
      (Real.abs_sin_le_abs.trans_eq q.abs_signedAngle)
  have ie : IntegrableOn (fun _ => e) unitInterval := integrableOn_const (by simp [unit_mass])
  have bound := integral_mono iw ((ig.const_mul A).add ie) each
  simp only [Pi.add_apply] at bound
  rw [integral_add (ig.const_mul A) ie, integral_const_mul, unit_const] at bound
  exact ew.le.trans (bound.trans_eq (by rw [← eg]))

theorem tile (hr : 0 < r) (h : r ≤ 1) (lip : LipschitzWith M ψ)
    (b : ∀ y, ψ y ∈ Icc (0 : ℝ) 1) (q : UnitSquare) :
    (∫ p in q.closedTile, test r ψ p) ≤
      (1 + q.inclination ^ 2) * (∫ p in q.closedTile, ψ p.2) +
        2 * (1 - r) * (M * q.inclination) := by
  exact (tile_fee hr h lip b q).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right (by linarith only [fee_tile q])
      (integral_nonneg fun _ => (b _).1)) _)

end Stripe

end SquarePacking.SquareCovering
