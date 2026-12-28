module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Padded section weights with mass tending to full width

The theorem needs only continuity and a bound on increments. A
linear taper gives both, even when the moving width falls a little
below its launch width.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

def taper (D r x : ℝ) := min 1 (max ((min x (D - x) - r) / r) 0)

theorem tapered_weight {l γ : ℝ} (pl : 0 < l) (pg : 0 < γ) (g : γ ≤ 1 / 10)
    (large : 10 ≤ γ * l) :
    let r := γ * l
    let D := l - r
    ∃ M : ℝ, Padded (taper D r) D M (3 / r) ∧
      (1 - 5 * γ) * l ≤ M ∧ D * (3 / r) ≤ 3 / γ ∧ 12 ≤ D := by
  intro r D
  have pr : 0 < r := mul_pos pg pl
  have size : 10 * r ≤ l := by unfold r; nlinarith
  have big : 10 ≤ r := large
  have len : 12 ≤ D := by unfold D; linarith
  have ordered : 2 * r ≤ D - 2 * r := by unfold D; linarith
  have bounds (x) : taper D r x ∈ Icc 0 1 :=
    ⟨le_min zero_le_one (le_max_right ..),min_le_left ..⟩
  have cont : Continuous (taper D r) := by unfold taper; fun_prop
  let M := ∫ x in Icc 0 D, taper D r x
  have mass : (1 - 5 * γ) * l ≤ M := by
    have middle : EqOn (taper D r) (fun _ => 1) (Icc (2*r) (D-2*r)) := by
      intro x hx
      apply min_eq_left
      apply le_trans _ (le_max_left ..)
      exact (le_div_iff₀ pr).mpr (by linarith [le_min hx.1 (by linarith [hx.2] : 2*r ≤ D-x)])
    have sub : Icc (2*r) (D-2*r) ⊆ Icc 0 D := Icc_subset_Icc (by positivity) (by linarith)
    have less : (∫ x in Icc (2*r) (D-2*r), taper D r x) ≤ M :=
      setIntegral_mono_set cont.integrableOn_Icc
        (ae_of_all _ fun x => (bounds x).1) (Filter.Eventually.of_forall fun _ h => sub h)
    rw [setIntegral_congr_fun measurableSet_Icc middle,setIntegral_const,smul_eq_mul,
      Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr ordered),mul_one] at less
    exact (show (1 - 5 * γ) * l = (D - 2*r) - 2*r by unfold D r; ring).trans_le less
  have mp : 0 < M := lt_of_lt_of_le (mul_pos (by linarith) pl) mass
  refine ⟨M,⟨⟨cont,fun x _ => bounds x,mp,rfl⟩,by positivity,?_,?_⟩,mass,?_,len⟩
  · intro x outside
    have le : min x (D - x) ≤ r := by
      by_contra! h
      have k := lt_min_iff.mp h
      exact outside ⟨by linarith [k.1],by linarith [k.2]⟩
    rw [taper,max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le) pr.le),
      min_eq_right zero_le_one]
  · intro x y step
    apply (abs_min_sub_min_le_max ..).trans
    apply max_le (by rw [sub_self,abs_zero]; positivity)
    apply (abs_max_sub_max_le_abs ..).trans
    rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos pr]
    apply div_le_div_of_nonneg_right _ pr.le
    apply (abs_min_sub_min_le_max ..).trans
    rw [sub_sub_sub_cancel_left,abs_sub_comm y x,max_self]
    exact step
  · rw [← mul_div_assoc,div_le_div_iff₀ pr pg]
    unfold D r
    nlinarith [mul_pos (mul_pos pg pl) pg]

theorem width_control :
    ∃ C > (0 : ℝ), ∀ {ι : Type} {tile : ι → UnitSquare} {δ : ℝ},
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      0 < δ → δ ≤ Real.pi / 8 →
      ∀ (Q : Tube tile δ), Q.a ≤ Q.b → Q.anchor ∈ Icc Q.l Q.r →
      ∀ t ∈ Icc Q.l Q.r, |Q.width t - (Q.b - Q.a)| ≤ C * Q.budget := by
  obtain ⟨C,hc,flow⟩ := packing_flow
  refine ⟨C,hc,?_⟩
  intro ι tile δ hd hp hs Q ab anchor t ht
  obtain ⟨cv,grad,_⟩ := flow tile hd hp hs Q.d
  have cw : Continuous (windowDensity tile ∘ Q.d.physical) :=
    (continuous_hole_charge _ 200).comp Q.d.physical.continuous
  exact (window_width Q.F cv ab anchor ht).trans (cost_from_density Q.F ab
    (anchor.1.trans anchor.2) cv cw (fun p _ => (grad p).trans
      (mul_le_mul_of_nonneg_left (wasteAt_le_windowDensity _ _) hc.le)))

/-- Use the launch width for the normalization, allowing either
sign of the distortion. The stage tolerance h is fixed first. -/
theorem launch_weight {l γ h : ℝ} {I : Set ℝ} {w : ℝ → ℝ}
    (pl : 0 < l) (pg : 0 < γ) (g : γ ≤ 1 / 10) (ph : 0 < h)
    (large : 10 ≤ γ * l) (slow : 3 ≤ h * (γ * l))
    (distortion : ∀ t ∈ I, |w t - l| ≤ γ * l) :
    ∃ f D M L, Padded f D M L ∧ 12 ≤ D ∧ 1 ≤ h * D ∧ L ≤ h ∧ D * L ≤ 3 / γ ∧
      (1 - 5 * γ) * l ≤ M ∧ l ≤ 2 * D ∧
      ∀ t ∈ I, D ≤ w t ∧ w t ≤ (1 + γ) * l := by
  obtain ⟨M,pad,mass,norm,len⟩ := tapered_weight pl pg g large
  have twice : 2 * (γ * l) ≤ l := by nlinarith
  have small : γ * l ≤ l - γ * l := by linarith
  refine ⟨_,_,_,_,pad,len,?_,(div_le_iff₀ (by positivity)).mpr slow,norm,mass,by linarith,?_⟩
  · linarith only [slow,mul_le_mul_of_nonneg_left small ph.le]
  intro t ht
  obtain ⟨a,b⟩ := abs_le.mp (distortion t ht)
  constructor <;> linarith

end SquarePacking.WastedSpace.SharpWaste.Charging
