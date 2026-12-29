module

public import SquarePacking.Deficiency.MovingWindows.Freeze
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Variation of a clipped discrepancy along a moving window

The reference need not be differentiable. The smooth derivative bound
is used only off the slabs and only where the weight is nonzero. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.MovingWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {v f g : Point → ℝ} {w : ℝ → ℝ} {t₀ D M l r : ℝ} {S : Finset ℝ}

theorem moving_interval (F : TransverseFlow v t₀) (hv : Continuous v) (a c : ℝ)
    (s : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (W : SectionWeight w D M)
    (ig : Integrable g) (ng : ∀ p, 0 ≤ g p) (lr : l ≤ r)
    (sep : Spaced S) (left : outside S l) (right : outside S r)
    (paid : ∀ t ∈ Icc l r, outside S t → ∀ x ∈ Icc 0 D, w x ≠ 0 →
      |fderiv ℝ f (F.position t a + x, t) (v (F.position t a, t), 1)| ≤
        g (F.position t a + x, t)) :
    let L := wallMean F a w D M f
    variation M (profile S (difference L s) id M c) l r ≤
      (∑ x ∈ included S l r, frozen L s M c x) +
        (ENNReal.ofReal (∫ z, g z) + variation M s l r) := by
  intro L
  let V := fun t => ∫ y in l..t, bill g y
  obtain ⟨ib, mass⟩ := bill_int ig
  have nn (t) : 0 ≤ bill g t := integral_nonneg fun _ => ng _
  have diff {x y} (h : x ≤ y) : V y - V x = ∫ t in Icc x y, bill g t := by
    unfold V
    rw [intervalIntegral.integral_interval_sub_left (ib.intervalIntegrable ..)
      (ib.intervalIntegrable ..), intervalIntegral.integral_of_le h, integral_Icc_eq_integral_Ioc]
  have mono : Monotone V := fun x y h => sub_nonneg.mp
    ((diff h).symm ▸ (integral_nonneg nn : 0 ≤ ∫ t in Icc x y, bill g t))
  let base := fun x y => ENNReal.ofReal (V y - V x) + variation M s x y
  have add {x y z} (xy : x ≤ y) (yz : y ≤ z) : base x y + base y z = base x z := by
    unfold base
    rw [add_add_add_comm, variation_add _ _ xy yz, ← ENNReal.ofReal_add
      (sub_nonneg.mpr (mono xy)) (sub_nonneg.mpr (mono yz)), sub_add_sub_cancel']
  have spaced (x) (hx : x ∈ included S l r) (y) (hy : y ∈ included S l r) (lt : x < y) :
      x + 1 / 8 ≤ y - 1 / 8 := by
    have b := sep _ (included_mem hx).1 _ (included_mem hy).1 lt.ne
    rw [abs_of_neg (sub_neg.mpr lt)] at b
    linarith
  apply le_trans (join _ _ base add lr spaced (fun _ m => (included_mem m).2) ?_ ?_)
  · unfold base
    rw [diff lr, ← mass]
    exact add_le_add le_rfl (add_le_add (ENNReal.ofReal_le_ofReal
      (setIntegral_le_integral ib (ae_of_all _ nn))) le_rfl)
  · intro u z lu uz zr clear
    have sub := Icc_subset_Icc lu zr
    have out (t) (m : t ∈ Icc u z) := outside_included left right (sub m) (clear t m)
    apply (two_variations (g := L) (s := s) M ?_).trans
    · apply add_le_add _ le_rfl
      apply variation_le W.pos.le mono
      intro x hx y hy xy
      rw [diff xy]
      have m := Icc_subset_Icc hx.1 hy.2
      exact wall_change F hv a hf W ig ng xy (fun t ht => paid t (sub (m ht)) (out t (m ht)))
    intro x hx y hy
    rw [profile, profile, patched_outside (out x hx), patched_outside (out y hy)]
    exact (cut_lipschitz ..).trans (difference_change L s x y)
  intro x hx
  rw [patched_cost sep _ _ _ _ (included_mem hx).1]
  exact (moving_slab L s M c x).trans (add_le_add le_rfl le_add_self)

end SquarePacking.Deficiency.MovingWindows
