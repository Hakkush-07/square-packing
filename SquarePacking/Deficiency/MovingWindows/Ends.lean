module

public import SquarePacking.Deficiency.MovingWindows.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Smooth variation on the two strips at the ends of a short step

Bound the signed mean up to the actual time endpoints. The enlarged
end strips are fixed before slab selection. Their costs are expressed
using only the smoothed local waste in the moving transverse interval. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.MovingWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}

/-- Keep only the transverse restriction here. Time is restricted in the integral. -/
def stripe (Q : Tube tile δ) : Set Point :=
  {p | Q.F.position p.2 Q.a < p.1 ∧ p.1 < Q.F.position p.2 Q.b}

def stripeWaste (Q : Tube tile δ) :=
  (stripe Q).indicator (wasteAt tile ∘ Q.d.physical)

def endWaste (Q : Tube tile δ) (u v : ℝ) :=
  (∫ t in Icc Q.l u, bill (stripeWaste Q) t) + ∫ t in Icc v Q.r, bill (stripeWaste Q) t

theorem stripe_measurable (Q : Tube tile δ) : MeasurableSet (stripe Q) :=
  (measurableSet_lt ((Q.F.continuous_trajectory Q.a).measurable.comp measurable_snd)
    measurable_fst).inter (measurableSet_lt measurable_fst
      ((Q.F.continuous_trajectory Q.b).measurable.comp measurable_snd))

theorem stripeWaste_nn (Q : Tube tile δ) (p : Point) : 0 ≤ stripeWaste Q p :=
  indicator_nonneg (fun _ _ => wasteAt_nonneg ..) _

theorem stripeWaste_integrable (Q : Tube tile δ) (ig : Integrable (wasteAt tile)) :
    Integrable (stripeWaste Q) :=
  ((physical_volume Q.d).integrable_comp_of_integrable ig).indicator (stripe_measurable Q)

theorem end_bound :
    ∃ J > (0 : ℝ), ∀ {ι : Type} {tile : ι → UnitSquare} {δ : ℝ},
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      Integrable (wasteAt tile) → 0 < δ → δ ≤ Real.pi / 8 →
      ∀ Q : Tube tile δ, Q.Basic → ∀ {u v : ℝ}, Q.l ≤ u → u ≤ v → v ≤ Q.r →
        ends Q u v ≤ ENNReal.ofReal (J * endWaste Q u v) := by
  obtain ⟨J, pj, grad⟩ := field_gradients
  obtain ⟨_, _, flow⟩ := packing_flow
  refine ⟨J, pj, ?_⟩
  intro ι tile δ hd ig hp hs Q T u v lu uv vr
  let g := fun p => J * stripeWaste Q p
  have int : Integrable g := (stripeWaste_integrable Q ig).const_mul J
  have nn (p) : 0 ≤ g p := mul_nonneg pj.le (stripeWaste_nn Q p)
  have pay (t) (ht : t ∈ Icc Q.l Q.r) (x) (_ : x ∈ Icc 0 Q.D) (nz : Q.w x ≠ 0) :
      let z := Q.F.position t Q.a
      |fderiv ℝ (sectionAngle tile δ Q.d) (z + x, t)
        (Q.d.sectionVelocity (capVelocity tile δ) (z, t), 1)| ≤ g (z + x, t) := by
    intro z
    have b := T.room t ht
    unfold Tube.width at b
    have m : x ∈ Icc 10 (Q.D - 10) := Classical.byContradiction fun h => nz (T.weight.zero x h)
    have inside : (z + x, t) ∈ stripe Q :=
      ⟨by dsimp [z]; linarith [m.1], by dsimp [z]; linarith [m.2]⟩
    have speed := (Q.speed hd hp hs (z, t)).trans
      (show 2 * δ ≤ 1 by linarith [Real.pi_le_four])
    rw [sectionAngle_rate hd hp, ← Real.norm_eq_abs]
    apply (ContinuousLinearMap.le_opNorm ..).trans
    rw [Q.d.physical.norm_map, Prod.norm_mk, norm_one, max_eq_right speed, mul_one]
    unfold g stripeWaste
    rw [indicator_of_mem inside]
    exact (grad tile hd hp hs _).1
  have ib := (bill_int int).1
  have nb (t) : 0 ≤ bill g t := integral_nonneg fun _ => nn _
  let V := fun t => ∫ y in Q.l..t, bill g y
  have diff {x y} (h : x ≤ y) : V y - V x = ∫ t in Icc x y, bill g t := by
    unfold V
    rw [intervalIntegral.integral_interval_sub_left (ib.intervalIntegrable ..)
      (ib.intervalIntegrable ..), intervalIntegral.integral_of_le h, integral_Icc_eq_integral_Ioc]
  have mono : Monotone V := fun x y h => sub_nonneg.mp
    ((diff h).symm ▸ (integral_nonneg nb : 0 ≤ ∫ t in Icc x y, bill g t))
  have est {a b : ℝ} (la : Q.l ≤ a) (ab : a ≤ b) (br : b ≤ Q.r) :
      variation Q.M Q.mean a b ≤ ENNReal.ofReal (J * ∫ t in Icc a b, bill (stripeWaste Q) t) := by
    apply le_trans (variation_le T.weight.pos.le mono ?_)
    · rw [diff ab, ← integral_const_mul]
      simp only [bill, g, integral_const_mul, le_refl]
    intro x hx y hy xy
    rw [diff xy]
    exact wall_change Q.F (flow tile hd hp hs Q.d).1.continuous Q.a
      (sectionAngle_smooth hd hp Q.d) T.weight.toSectionWeight int nn xy
      (fun t ht => pay t (Icc_subset_Icc (la.trans hx.1) (hy.2.trans br) ht))
  apply (add_le_add (est le_rfl lu (uv.trans vr)) (est (lu.trans uv) vr le_rfl)).trans
  have pos (t) : 0 ≤ bill (stripeWaste Q) t := integral_nonneg fun _ => stripeWaste_nn Q _
  rw [← ENNReal.ofReal_add (mul_nonneg pj.le (integral_nonneg pos))
    (mul_nonneg pj.le (integral_nonneg pos)), ← mul_add]
  exact le_rfl

end SquarePacking.Deficiency.MovingWindows
