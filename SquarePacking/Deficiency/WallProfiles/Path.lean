module

public import SquarePacking.Deficiency.MovingWindows.Select
public import SquarePacking.WastedSpace.SharpWaste.Spans.LongProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparison with the selected long profile

Bound the time error uniformly for every path in the closed strip.
Only the interpolation slabs and the physical weight enter here. The
short-window phase and the price of the contacts are irrelevant. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallProfiles

open WastedSpace.SharpWaste

open Charging Spans

variable {ι : Type} {tile : ι → UnitSquare} {δ ρ η B C : ℝ}
    {Q : Tube tile δ} {R : Work}

/-- The interpolated magnitude differs from the physical tilt by the
row oscillation and a single interpolation error. Charge both to the
same integral of the row density. -/
theorem path_error (data : MovingWindows.Selected Q R ρ η B)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (nc : 0 ≤ C)
    (grad : ∀ p, ‖fderiv ℝ (sectionAngle tile δ Q.d) p‖ ≤ gradDensity tile Q.d C p)
    {W : ℝ} (pw : 0 < W) (mass : W ≤ 2 * Q.M) (zero : Q.slope = 0)
    {y : ℝ → ℝ} (inside : ∀ t, y t ∈ closedStrip Q t)
    (scalar : ∀ t ∈ Icc Q.l Q.r,
      magnitude tile δ Q.d (y t, t) = |sectionAngle tile δ Q.d (y t, t)|) :
    pathLoss (magnitude tile δ Q.d) Q R y ≤
      ENNReal.ofReal ((2 * W + 2) * C * Q.budget / W) := by
  have times : Icc R.first R.last ⊆ Icc Q.l Q.r :=
    Icc_subset_Icc (by linarith [data.start]) (by linarith [data.stop])
  have row := row_cont data.toBasic C
  have nn := row_nn Q nc
  have cf := sectionAngle_smooth hd hp Q.d
  have cm : Continuous Q.mean := continuous_wallMean _ _ data.weight.toSectionWeight cf.continuous
  have cp : Continuous Q.discrepancy := (cm.sub continuous_const).abs
  have patch : Continuous (patchError Q R) :=
    ((continuous_patched data.slabs.separated cp).sub cp).abs
  have cost : (∫ t in Icc R.first R.last, Q.M * patchError Q R t) ≤
      ∫ t in Icc R.first R.last, rowCost Q C t := by
    apply patch_loss data.slabs data.left data.right cp data.weight.pos row nn
    intro c hc x hx z hz
    have sub := (included_mem hc).2.trans times
    apply (abs_abs_sub_abs_le_abs_sub ..).trans
    rw [sub_sub_sub_cancel_right, slab, row_integral Q (by linarith : c - 1 / 8 ≤ c + 1 / 8)]
    obtain ⟨_, _, flow⟩ := packing_flow
    apply wall_mean_change Q.F (flow tile hd hp hs Q.d).1.continuous (section_speed hd hp hs Q.d)
      cf (continuous_density ..) grad data.weight.toSectionWeight data.order _ hx hz
    exact fun t ht => le_sub_iff_add_le'.mp (data.room t (sub ht))
  have total : (∫ t in Icc R.first R.last, rowCost Q C t) ≤ C * Q.budget := by
    apply (setIntegral_mono_set row.integrableOn_Icc (ae_of_all _ nn)
      (Filter.Eventually.of_forall times)).trans_eq
    rw [row_integral Q (by linarith [data.time] : Q.l ≤ Q.r), Tube.budget, ← swept_multiple]
    rfl
  have cont : Continuous (profileError Q R C) := (continuous_const.mul row).add patch
  have pos (t) : 0 ≤ profileError Q R C t :=
    add_nonneg (mul_nonneg (by norm_num) (nn t)) (abs_nonneg _)
  calc
    _ ≤ ∫⁻ t in Icc R.first R.last, ENNReal.ofReal (profileError Q R C t) := by
      refine setLIntegral_mono' measurableSet_Icc fun t ht => ENNReal.ofReal_le_ofReal ?_
      exact profile_error data.toBasic hd hp grad zero (times ht) (inside t) (scalar t (times ht)) R
    _ ≤ _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal cont.integrableOn_Icc (ae_of_all _ pos)]
      apply ENNReal.ofReal_le_ofReal
      unfold Spans.profileError
      rw [le_div_iff₀' pw, integral_add (row.integrableOn_Icc.const_mul 2)
        patch.integrableOn_Icc, integral_const_mul]
      rw [integral_const_mul] at cost
      have np : 0 ≤ ∫ t in Icc R.first R.last, patchError Q R t :=
        integral_nonneg fun _ => abs_nonneg _
      linarith only [mul_le_mul_of_nonneg_right mass np, cost, total,
        mul_le_mul_of_nonneg_left total pw.le]

end SquarePacking.Deficiency.WallProfiles
