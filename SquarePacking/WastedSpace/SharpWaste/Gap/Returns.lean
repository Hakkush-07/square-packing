module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Ledger
public import SquarePacking.WastedSpace.SharpWaste.Gap.Localization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite-distance saturation tests in the two directions
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter

/-- One long excursion in coordinates pulled back to the leaf. Any
loss from replacing the material field by the interval is paid at both
ends of the translation. -/
theorem long_difference {a b l : ℝ} (pl : 0 < l) (room : a + l ≤ b)
    (f : ℝ → ℝ) (hf : Integrable f)
    (he : Integrable (fun x => |f x - (Ico a b).indicator (fun _ => (1 : ℝ)) x|)) :
    2 * l - 4 * (∫ x, |f x - (Ico a b).indicator (fun _ => (1 : ℝ)) x|) ≤
      ∫ x, |f x - f (x - l)| := by
  let E := fun x => |f x - (Ico a b).indicator (fun _ => (1 : ℝ)) x|
  change Integrable E at he
  let G := fun x => f x - f (x - l)
  have sh {g : ℝ → ℝ} (hg : Integrable g) : Integrable (fun x => g (x - l)) := by
    simp only [sub_eq_add_neg]
    exact hg.comp_add_right _
  have eq (g : ℝ → ℝ) : (∫ x, g (x - l)) = ∫ x, g x := by
    simp only [sub_eq_add_neg,integral_add_right_eq_self]
  have ig : Integrable G := hf.sub (sh hf)
  have pos : Integrable (fun x => max (G x) 0) := ig.pos_part
  have gain : l ≤ (∫ x, max (G x) 0) + (∫ x, E x) + (∫ x, E x) := by
    have h : (∫ x, (Ico a (a + l)).indicator (fun _ => (1 : ℝ)) x) ≤
        ∫ x, max (G x) 0 + E x + E (x - l) := by
      apply integral_mono ((integrable_indicator_iff measurableSet_Ico).mpr
        (integrableOn_const measure_Ico_lt_top.ne)) ((pos.add he).add (sh he))
      intro x
      change (Ico a (a + l)).indicator (fun _ => (1 : ℝ)) x ≤
        max (G x) 0 + E x + E (x - l)
      by_cases hx : x ∈ Ico a (a + l)
      · have u : x ∈ Ico a b := ⟨hx.1,hx.2.trans_le room⟩
        have v : x - l ∉ Ico a b := fun h => by linarith [hx.2,h.1]
        rw [indicator_of_mem hx]
        apply le_trans _ (add_le_add (add_le_add (le_max_left _ _) le_rfl) le_rfl)
        unfold G E
        rw [indicator_of_mem u,indicator_of_notMem v]
        linarith [neg_le_abs (f x - 1),le_abs_self (f (x - l) - 0)]
      rw [indicator_of_notMem hx]
      exact add_nonneg (add_nonneg (le_max_right ..) (abs_nonneg _)) (abs_nonneg _)
    rw [integral_indicator measurableSet_Ico,setIntegral_const,smul_eq_mul,mul_one,
      Real.volume_real_Ico,add_sub_cancel_left,max_eq_left pl.le,
      integral_add (f := fun x => max (G x) 0 + E x) (pos.add he) (sh he),
      integral_add pos he,eq E] at h
    exact h
  have flux : (∫ x, G x) ≤ 0 := by
    unfold G
    rw [integral_sub hf (sh hf),eq,sub_self]
  have result := return_cost G ig _ 0
    (show l - 2 * (∫ x, E x) ≤ ∫ x, max (G x) 0 by linarith) flux
  change 2 * l - 4 * (∫ x, E x) ≤ ∫ x, |G x|
  linarith

/-- The sign is chosen separately for each span. Integrate over the
regular pairs only. There is no need for a measurable lift of the
integer, or an upper bound on the size of a withdrawal. -/
theorem shifted_gain {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {u : ℝ} (pu : 0 ≤ u) (su : u ≤ 1 / 2) (g d e : α → ℝ)
    (ig : Integrable g μ) (id : Integrable d μ) (ie : Integrable e μ)
    (ratio : ∀ᵐ z ∂μ, 0 ≤ g z ∧ 0 ≤ d z ∧ 0 ≤ e z ∧
      ∃ n : ℤ, |g z - d z - (u + n)| ≤ e z) :
    u * μ.real univ - 2 * u * (∫ z, d z ∂μ) - 2 * (∫ z, e z ∂μ) ≤ ∫ z, g z ∂μ := by
  have h : (∫ _z, u ∂μ) ≤ ∫ z, g z + 2 * u * d z + 2 * e z ∂μ := by
    apply integral_mono_ae (integrable_const _) ((ig.add (id.const_mul _)).add (ie.const_mul _))
    filter_upwards [ratio] with z hz
    obtain ⟨p,q,r,n,step⟩ := hz
    let s : Step u := ⟨g z,d z,e z,some n,p,q,r,fun m h => by
      rw [← Option.some.inj h]; exact step⟩
    change u ≤ g z + 2 * u * d z + 2 * e z
    exact (le_add_of_nonneg_left s.nonneg).trans (s.charge pu su)
  rw [integral_const,smul_eq_mul,integral_add (f := fun z => g z + 2 * u * d z)
    (ig.add (id.const_mul _)) (ie.const_mul 2),
    integral_add ig (id.const_mul _),integral_const_mul,integral_const_mul] at h
  linarith

end SquarePacking.WastedSpace.SharpWaste.Gap
