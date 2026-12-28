module

public import SquarePacking.WastedSpace.SharpWaste.DiagonalPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Recovering the product of profile tests

For a horizontal profile depending on y alone and a vertical profile
depending on x alone the two mixed integrals vanish. The pure background
term is exactly the diagonal integral over the box.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {R e : ℝ} {a b : ℝ → ℂ} {u v : ℝ → ℂ}

def tensorTest (a b : ℝ → ℂ) (p : Point) : ℂ := a p.1 * b p.2

private theorem tensor_integrable (ha : IntegrableOn a (spanI R)) (hb : IntegrableOn b (spanI R)) :
    IntegrableOn (tensorTest a b) (box 0 R) := by
  rw [IntegrableOn, restrict_centered_box]
  exact ha.mul_prod hb

theorem integral_tensorTest (a b : ℝ → ℂ) (R : ℝ) :
    (∫ p in box 0 R, tensorTest a b p) =
      (∫ x in spanI R, a x) * ∫ y in spanI R, b y := by
  rw [centered_box, Measure.volume_eq_prod]
  exact setIntegral_prod_mul ..

theorem DiagonalTest.mul_integrable (ha : DiagonalTest R e a) (mu : Measurable u)
    (hu : ∀ x, ‖u x‖ ≤ 1) :
    IntegrableOn (fun x => a x * u x) (spanI R) := by
  apply ha.integrable.integrableOn.norm.mono' (ha.measurable.mul mu).aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hu x)

private theorem DiagonalTest.mixed_integrable (ha : DiagonalTest R e a) (mu : Measurable u)
    (hu : ∀ x, ‖u x‖ ≤ 1) (c : ℂ) :
    IntegrableOn (fun x => a x * gridPhase x * (u x - c)) (spanI R) := by
  have m := ha.measurable.mul continuous_gridPhase.measurable
  apply (ha.integrable.integrableOn.norm.mul_const (1 + ‖c‖)).mono'
    (m.mul (mu.sub measurable_const)).aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Pi.mul_apply, Pi.mul_apply, Pi.sub_apply, norm_mul, norm_mul, norm_gridPhase, mul_one]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add (hu x) le_rfl))
    (norm_nonneg _)

/-- The exact algebraic part of (A4) with arbitrary bounded profiles. -/
theorem profile_product_identity (hr : 0 ≤ R) (ha : DiagonalTest R e a) (hb : DiagonalTest R e b)
    (mu : Measurable u) (mv : Measurable v) (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ x, ‖v x‖ ≤ 1) :
    (∫ p in box 0 R, diagonalResidual a b (u ∘ Prod.snd) (v ∘ Prod.fst) p) =
      (∫ x in spanI R, a x * v x) * ∫ y in spanI R, b y * u y := by
  let c := gridPhase R
  let f := fun p => phaseTest a b p (u p.2) (v p.1)
  let g := fun p => phaseTest a b p c c
  let A := fun x => a x * gridPhase x * (v x - c)
  let B := fun y => b y * gridPhase y * (u y - c)
  have eq : (fun p => f p - g p) = fun p =>
      tensorTest (fun x => a x * v x) (fun y => b y * u y) p -
        tensorTest A b p - tensorTest a (fun y => B y + b y * (c * c)) p := by
    funext p
    unfold f g phaseTest tensorTest A B
    ring
  have fin : volume (box (0 : Point) R) ≠ ⊤ := (compact_box _ _).measure_ne_top
  have fi : IntegrableOn f (box 0 R) :=
    integrableOn_phaseTest ha hb (mu.comp measurable_snd) (mv.comp measurable_fst)
      (fun _ => hu _) (fun _ => hv _) fin
  have gi : IntegrableOn g (box 0 R) :=
    integrableOn_phaseTest ha hb measurable_const measurable_const
      (fun _ => (norm_gridPhase _).le) (fun _ => (norm_gridPhase _).le) fin
  have wi : IntegrableOn (weightedMode a b) (box 0 R) :=
    (continuous_weightedMode ha hb).continuousOn.integrableOn_compact (compact_box _ _)
  have ia := tensor_integrable (ha.mul_integrable mv hv) (hb.mul_integrable mu hu)
  have ib : IntegrableOn (tensorTest A b) (box 0 R) :=
    tensor_integrable (ha.mixed_integrable mv hv c) hb.integrable.integrableOn
  have ic : IntegrableOn (tensorTest a (fun y => B y + b y * (c * c))) (box 0 R) :=
    tensor_integrable ha.integrable.integrableOn
      ((hb.mixed_integrable mu hu c).add (hb.integrable.integrableOn.mul_const (c * c)))
  have iab : IntegrableOn (fun p =>
      tensorTest (fun x => a x * v x) (fun y => b y * u y) p - tensorTest A b p)
      (box 0 R) := ia.sub ib
  change (∫ p in box 0 R, f p - weightedMode a b p) = _
  rw [integral_sub fi wi, ← box_diagonal_identity ha hb hr,
    ← integral_sub fi gi, eq, integral_sub iab ic, integral_sub ia ib]
  simp only [integral_tensorTest, ha.zero, hb.zero, mul_zero, zero_mul, sub_zero]

end SquarePacking.WastedSpace.SharpWaste
