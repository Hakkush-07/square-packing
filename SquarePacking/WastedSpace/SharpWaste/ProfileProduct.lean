module

public import SquarePacking.WastedSpace.SharpWaste.DiagonalProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The diagonal product after profile substitution

The directional phases use section coordinates. Swap the arguments
of the horizontal phase when both are tested at a common point.
The two errors carry the area scaling e².
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {R e : ℝ} {a b : ℝ → ℂ} {F G : Point → ℂ}

def profileTest (a : ℝ → ℂ) (F : Point → ℂ) (R : ℝ) : ℂ :=
  ∫ x in spanI R, a x * lineProfile F R x

/-- The two profile errors are measured in their own section coordinates. -/
theorem profile_product_le (hr : 0 < R) (ha : DiagonalTest R e a) (hb : DiagonalTest R e b)
    (mf : Measurable F) (mg : Measurable G) (hf : ∀ p, ‖F p‖ = 1) (hg : ∀ p, ‖G p‖ = 1) :
    ‖profileTest a G R‖ * ‖profileTest b F R‖ ≤
      ‖∫ p in box 0 R, diagonalResidual a b (F ∘ Prod.swap) G p‖ +
        2 * e ^ 2 * ((∫ p in box 0 R, profileError F R p) +
          ∫ p in box 0 R, profileError G R p) := by
  let u := lineProfile F R
  let v := lineProfile G R
  have mu : Measurable u := measurable_lineProfile mf R
  have mv : Measurable v := measurable_lineProfile mg R
  have hu (x) : ‖u x‖ ≤ 1 := norm_lineProfile_le hr hf x
  have hv (x) : ‖v x‖ ≤ 1 := norm_lineProfile_le hr hg x
  let f := diagonalResidual a b (F ∘ Prod.swap) G
  let g := diagonalResidual a b (u ∘ Prod.snd) (v ∘ Prod.fst)
  have fi : IntegrableOn f (box 0 R) :=
    (integrable_diagonalResidual ha hb (mf.comp measurable_swap) mg
      (fun p => (hf _).le) (fun p => (hg p).le)).integrableOn
  have gi : IntegrableOn g (box 0 R) :=
    (integrable_diagonalResidual ha hb (mu.comp measurable_snd) (mv.comp measurable_fst)
      (fun _ => hu _) (fun _ => hv _)).integrableOn
  have iF : IntegrableOn (fun p => profileError F R p.swap) (box 0 R) := by
    have h := integrableOn_profileError hr mf hf
    rw [IntegrableOn, restrict_centered_box] at h ⊢
    exact h.swap
  have iG := integrableOn_profileError hr mg hg
  have sum : IntegrableOn (fun p => profileError F R p.swap + profileError G R p) (box 0 R) :=
    iF.add iG
  have cost : ‖∫ p in box 0 R, f p - g p‖ ≤
      ∫ p in box 0 R, 2 * e ^ 2 * (profileError F R p.swap + profileError G R p) := by
    apply (norm_integral_le_integral_norm _).trans
    apply setIntegral_mono_on (fi.sub gi).norm (sum.const_mul _) (measurableSet_box ..)
    intro p _
    change ‖f p - g p‖ ≤ 2 * e ^ 2 * _
    unfold f g diagonalResidual
    rw [sub_sub_sub_cancel_right]
    exact phaseTest_diff ha hb p (hu p.2) (hg p).le
  rw [integral_sub fi gi, integral_const_mul, integral_add iF iG,
    restrict_centered_box, integral_prod_swap (profileError F R),
    ← restrict_centered_box] at cost
  rw [← norm_mul, profileTest, profileTest, ← profile_product_identity hr.le ha hb mu mv hu hv]
  apply (norm_le_norm_sub_add _ (∫ p in box 0 R, f p)).trans
  rw [norm_sub_rev, add_comm]
  exact add_le_add le_rfl cost

end SquarePacking.WastedSpace.SharpWaste
