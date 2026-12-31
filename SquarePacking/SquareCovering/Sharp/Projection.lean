module

public import SquarePacking.SquareCovering.Sharp.Envelope
public import SquarePacking.SquareCovering.Sharp.Exterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import all SquarePacking.Geometry.OrientationGradient
import all SquarePacking.Geometry.OrientationEnergy

/-! # Uniform line and square integral bounds for the positive majorant -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s l r : ℝ}
  {d : TransportDirection} {H : ℝ} {p : Point} {i : Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))}

theorem envelope_support (c : Covers t (rect L L)) (opt : n = number ⊤ L)
    (p : Point) (off : p ∉ box 0 (L + 68)) : envelope t p = 0 := by
  have e : envelope t p ∈ Icc 0 0 := by
    apply envelope_between
    intro x hx
    refine ⟨peak_nonneg _ _, peak_le le_rfl ?_⟩
    intro i h
    obtain ⟨y, hy, hi, _⟩ := essential c opt i
    have a := near_box (disk_subset_box _ _ hx)
    have b := near_box (disk_subset_box _ _ ((t i).closedTile_subset_disk hi))
    have d : dist y (0 : Point) ≤ L := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simpa [abs_of_nonneg hy.1.1, abs_of_nonneg hy.2.1] using
        (max_le hy.1.2 hy.2.2)
    exfalso
    apply off
    rw [mem_box_iff, ← Real.dist_eq, ← Real.dist_eq, ← max_le_iff, ← Prod.dist_eq]
    linarith only [a, b, d, h, dist_comm x p, dist_comm y (t i).center,
      dist_triangle p x (0 : Point), dist_triangle x (t i).center (0 : Point),
      dist_triangle (t i).center y (0 : Point)]
  exact e.2.antisymm e.1

theorem envelope_compact (c : Covers t (rect L L)) (opt : n = number ⊤ L) :
    HasCompactSupport (envelope t) :=
  exists_compact_iff_hasCompactSupport.mp ⟨_, compact_box 0 (L + 68), envelope_support c opt⟩

theorem projection :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L : ℝ}, Covers t (rect L L) →
      0 ≤ L → n = number ⊤ L →
      let B := C * (n - L ^ 2 : ℝ)
      (∫ p, envelope t p ^ 2) ≤ B ^ 2 ∧ ∃ X Y : ℝ → ℝ,
        Integrable X ∧ Integrable Y ∧ (∀ x, 0 ≤ X x) ∧ (∀ y, 0 ≤ Y y) ∧
        (∫ x, X x) ≤ B ∧ (∫ y, Y y) ≤ B ∧
        ∀ p : Point, envelope t p ≤ X p.1 ∧ envelope t p ≤ Y p.2 := by
  obtain ⟨K, hk, control⟩ := mass_control
  let A := 256 * kernelVariation * K
  have na : 0 ≤ A := by have := variation_nonneg; unfold A; positivity
  refine ⟨A * (diskArea 200).toReal + 1, by positivity, ?_⟩
  intro n t L c hl opt B
  let G := fun p => ‖physicalGradient (envelope t) p‖
  have hc := envelope_compact c opt
  have reg : ContDiff ℝ 1 (envelope t) := (envelope_regular t).of_le (by simp)
  have hi : Integrable G (volume.prod volume) :=
    (continuous_physicalGradient reg).norm.integrable_of_hasCompactSupport
      (compactSupport_gradientNorm hc)
  obtain ⟨iw, ew⟩ := density_integral c hl 200
  have total : (∫ p, G p) ≤ B := by
    apply le_trans _ (show (∫ p, A * density t L 200 p) ≤ B from ?_)
    · apply integral_mono hi (iw.const_mul A)
      intro p
      apply (norm_physicalGradient_le _ _).trans
      exact (mul_le_mul_of_nonneg_left (envelope_gradient c hl hk.le (control hl c) p)
        (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by unfold A; ring)
    rw [integral_const_mul, ew]
    have np : L ^ 2 ≤ (n : ℝ) := by simpa [sq] using c.area_le_card hl hl
    unfold B
    linarith only [np]
  refine ⟨(integral_sq_le_sq_integral_gradient reg hc).trans
    (pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) total _),
    fun x => ∫ y, G (x, y), fun y => ∫ x, G (x, y),
    hi.integral_prod_left, hi.integral_prod_right,
    fun _ => integral_nonneg fun _ => norm_nonneg _,
      fun _ => integral_nonneg fun _ => norm_nonneg _,
    (integral_prod G hi).symm.trans_le total, (integral_prod_symm G hi).symm.trans_le total, ?_⟩
  intro p
  simpa only [abs_of_nonneg (envelope_bounds t p).1] using abs_le_coordinate_integrals reg hc p

end SquarePacking.SquareCovering.Sharp
