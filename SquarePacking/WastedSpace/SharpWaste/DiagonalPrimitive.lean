module

public import SquarePacking.WastedSpace.SharpWaste.DiagonalTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integration by parts for the diagonal test

Integrate over the triangle l ≤ t ≤ x ≤ u in both orders. The boundary
term vanishes on complete unit intervals by periodicity and on the full
test interval because the primitive starts at zero.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

open Fourier

private theorem triangle_swap {l u : ℝ} {f g : ℝ → ℂ}
    (hf : IntegrableOn f (Icc l u)) (hg : IntegrableOn g (Icc l u)) :
    (∫ t in Icc l u, f t * ∫ x in Icc t u, g x) =
      ∫ x in Icc l u, (∫ t in Icc l x, f t) * g x := by
  let H := fun t x => if t ≤ x then f t * g x else 0
  have hi : Integrable (Function.uncurry H)
      ((volume.restrict (Icc l u)).prod (volume.restrict (Icc l u))) := by
    have m : MeasurableSet {p : Point | p.1 ≤ p.2} := measurableSet_le measurable_fst measurable_snd
    have eq : Function.uncurry H = {p : Point | p.1 ≤ p.2}.indicator
        (fun p => f p.1 * g p.2) := by
      funext p
      simp [indicator, H, Function.uncurry]
    rw [eq]
    exact (hf.mul_prod hg).indicator m
  apply Eq.trans _ ((integral_integral_swap (f := H) hi).trans _)
  · apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    have eq : Icc l u ∩ Ici t = Icc t u := by
      ext x
      simp only [mem_inter_iff, mem_Icc, mem_Ici]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨ht.1.trans h.1, h.2⟩, h.1⟩⟩
    dsimp only
    rw [← eq, ← setIntegral_indicator measurableSet_Ici, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x _
    simp [H, indicator]
  · apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    have eq : Icc l u ∩ Iic x = Icc l x := by
      ext t
      simp only [mem_inter_iff, mem_Icc, mem_Iic]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hx.2⟩, h.2⟩⟩
    dsimp only
    rw [← eq, ← setIntegral_indicator measurableSet_Iic, ← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Icc
    intro t _
    simp [H, indicator]

private theorem grid_integral {l u : ℝ} (h : l ≤ u) :
    (∫ x in Icc l u, frequency 1 * gridPhase x) = gridPhase u - gridPhase l := by
  have hn : frequency 1 ≠ 0 := by
    simp [frequency, Real.pi_ne_zero, Complex.I_ne_zero]
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h]
  have eq : gridPhase = mode 1 := by ext; simp [mode]
  rw [eq, integral_mode_eq (by norm_num : (1 : ℝ) ≠ 0), mul_div_cancel₀ _ hn]

def testWeight (a : ℝ → ℂ) (x : ℝ) : ℂ := frequency 1 * testPrimitive a x

namespace DiagonalTest

variable {R e : ℝ} {a : ℝ → ℂ}

/-- An exact primitive identity for measurable densities. Either the
initial value of the primitive is zero or the endpoint phases coincide. -/
theorem primitive_identity (h : DiagonalTest R e a) {l u : ℝ} (le : l ≤ u)
    (ends : testPrimitive a l = 0 ∨ gridPhase u = gridPhase l) :
    (∫ t in Icc l u, a t * (gridPhase u - gridPhase t)) =
      ∫ x in Icc l u, testWeight a x * gridPhase x := by
  let g := fun x => frequency 1 * gridPhase x
  have ig : IntegrableOn g (Icc l u) :=
    (continuous_const.mul continuous_gridPhase).continuousOn.integrableOn_compact isCompact_Icc
  have ipg : IntegrableOn (fun x => testPrimitive a x * g x) (Icc l u) :=
    (h.continuous_primitive.mul (continuous_const.mul continuous_gridPhase)).continuousOn
      |>.integrableOn_compact isCompact_Icc
  calc
    _ = ∫ t in Icc l u, a t * ∫ x in Icc t u, g x := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      dsimp only
      rw [show (∫ x in Icc t u, g x) = _ from grid_integral ht.2]
    _ = ∫ x in Icc l u, (∫ t in Icc l x, a t) * g x :=
      triangle_swap h.integrable.integrableOn ig
    _ = ∫ x in Icc l u, testPrimitive a x * g x - testPrimitive a l * g x := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      dsimp only
      rw [← h.sub_primitive hx.1, sub_mul]
    _ = _ := by
      rw [integral_sub ipg (ig.const_mul _), integral_const_mul,
        show (∫ x in Icc l u, g x) = _ from grid_integral le]
      have hz : testPrimitive a l * (gridPhase u - gridPhase l) = 0 := by
        rcases ends with hl | he
        · rw [hl, zero_mul]
        · rw [he, sub_self, mul_zero]
      rw [hz, sub_zero]
      apply setIntegral_congr_fun measurableSet_Icc
      intro x _
      unfold testWeight g
      ring

theorem unit_identity (h : DiagonalTest R e a) (c : ℝ) :
    (∫ t in Icc (c - 1 / 2) (c + 1 / 2), a t * (gridPhase (c - 1 / 2) - gridPhase t)) =
      ∫ x in Icc (c - 1 / 2) (c + 1 / 2), testWeight a x * gridPhase x := by
  have same : gridPhase (c + 1 / 2) = gridPhase (c - 1 / 2) := by
    rw [← gridPhase_sub_one (c + 1 / 2), show c + 1 / 2 - 1 = c - 1 / 2 by ring]
  rw [← h.primitive_identity (by linarith) (Or.inr same), same]

end DiagonalTest

end SquarePacking.WastedSpace.SharpWaste
