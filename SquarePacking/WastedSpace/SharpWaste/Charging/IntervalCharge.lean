module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Patched
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Variation of a complete working interval

The smooth estimate is only needed on the support of the window
weight outside the slabs. The integral on the right may be taken
over the whole working region.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {v f g : Point → ℝ} {w φ : ℝ → ℝ} {s a D M l r c : ℝ} {S : Finset ℝ}

theorem interval_charge (F : TransverseFlow v s) (hv : Continuous v) (a σ c : ℝ)
    (hf : ContDiff ℝ 1 f) (W : SectionWeight w D M)
    (ig : Integrable g) (ng : ∀ p, 0 ≤ g p) (lr : l ≤ r)
    (sep : Spaced S) (left : outside S l) (right : outside S r)
    (contract : ∀ x y, |φ x - φ y| ≤ |x - y|)
    (paid : ∀ t ∈ Icc l r, outside S t → ∀ x ∈ Icc 0 D, w x ≠ 0 →
      |fderiv ℝ f (F.position t a + x, t) (v (F.position t a, t), 1)| ≤
        g (F.position t a + x, t)) :
    let P := fun t => |wallMean F a w D M f t - σ|
    variation M (profile S P φ M c) l r ≤
      (∑ x ∈ included S l r, slabCost P φ M c x) + ENNReal.ofReal (∫ z, g z) := by
  intro P
  let V := fun t => ∫ y in l..t, bill g y
  obtain ⟨ib,mass⟩ := bill_int ig
  have nn (t) : 0 ≤ bill g t := integral_nonneg fun _ => ng _
  have diff {x y} (h : x ≤ y) : V y - V x = ∫ t in Icc x y, bill g t := by
    unfold V
    rw [intervalIntegral.integral_interval_sub_left (ib.intervalIntegrable ..)
      (ib.intervalIntegrable ..),intervalIntegral.integral_of_le h,integral_Icc_eq_integral_Ioc]
  have mono : Monotone V := fun x y h => sub_nonneg.mp
    ((diff h).symm ▸ (integral_nonneg nn : 0 ≤ ∫ t in Icc x y, bill g t))
  have spaced (x) (hx : x ∈ included S l r) (y) (hy : y ∈ included S l r) (lt : x < y) :
      x + 1 / 8 ≤ y - 1 / 8 := by
    have b := sep _ (included_mem hx).1 _ (included_mem hy).1 lt.ne
    rw [abs_of_neg (sub_neg.mpr lt)] at b
    linarith
  apply le_trans (variation_join _ mono lr spaced (fun _ m => (included_mem m).2) ?_)
  · apply add_le_add
    · exact le_of_eq (Finset.sum_congr rfl fun x m => patched_cost sep P φ M c (included_mem m).1)
    apply ENNReal.ofReal_le_ofReal
    rw [diff lr, ← mass]
    exact setIntegral_le_integral ib (ae_of_all _ nn)
  intro u z lu uz zr clear
  have sub := Icc_subset_Icc lu zr
  have out (t) (m : t ∈ Icc u z) := outside_included left right (sub m) (clear t m)
  apply variation_le W.pos.le mono
  intro x hx y hy xy
  have m := Icc_subset_Icc hx.1 hy.2
  have cost := wall_change F hv a hf W ig ng xy (fun t ht => paid t (sub (m ht)) (out t (m ht)))
  rw [diff xy]
  apply le_trans _ cost
  apply mul_le_mul_of_nonneg_left _ W.pos.le
  rw [profile,profile,patched_outside (out x hx),patched_outside (out y hy)]
  apply (contract ..).trans
  apply (cut_lipschitz ..).trans
  unfold P
  exact (abs_abs_sub_abs_le ..).trans_eq (by rw [sub_sub_sub_cancel_right])

end SquarePacking.WastedSpace.SharpWaste.Charging
