module

public import SquarePacking.WastedSpace.SharpWaste.Spans.ScalarWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Error along one material path

Every path in a window has the same time majorant. Integrating
against the entering labels therefore needs no change of density.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

variable {ι : Type} {tile : ι → UnitSquare} {δ ρ η κ B H C : ℝ}
    {Q : Tube tile δ} {R : Work}

theorem continuous_patch_error (data : Q.Ready R ρ η κ B H)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) : Continuous (patchError Q R) := by
  have cf := sectionAngle_smooth hd hp Q.d
  have cm : Continuous Q.mean := continuous_wallMean _ _ data.weight.toSectionWeight cf.continuous
  have cp : Continuous Q.discrepancy := (cm.sub continuous_const).abs
  exact ((continuous_patched data.slabs.separated cp).sub cp).abs

theorem profile_total (data : Q.Ready R ρ η κ B H)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (nc : 0 ≤ C)
    (grad : ∀ p, ‖fderiv ℝ (sectionAngle tile δ Q.d) p‖ ≤ gradDensity tile Q.d C p)
    {W : ℝ} (pw : 0 < W) (mass : W ≤ 2 * Q.M) :
    W * (∫ t in Icc R.first R.last, profileError Q R C t) ≤
      (2 * W + 2) * C * Q.budget := by
  have i := (row_cont data.toBasic C).integrableOn_Icc (a := R.first) (b := R.last)
    (μ := volume)
  have j := (continuous_patch_error data hd hp).integrableOn_Icc (a := R.first) (b := R.last)
    (μ := volume)
  have patch := patch_total data hd hp hs nc grad
  have row := row_total data nc
  rw [integral_const_mul] at patch
  unfold profileError
  rw [integral_add (i.const_mul 2) j,integral_const_mul]
  have pos : 0 ≤ ∫ t in Icc R.first R.last, patchError Q R t :=
    integral_nonneg fun _ => abs_nonneg _
  linarith only [mul_le_mul_of_nonneg_right mass pos,patch,mul_le_mul_of_nonneg_left row pw.le]

theorem material_loss (data : Q.Ready R ρ η κ B H)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (nc : 0 ≤ C)
    (grad : ∀ p, ‖fderiv ℝ (sectionAngle tile δ Q.d) p‖ ≤ gradDensity tile Q.d C p)
    {W : ℝ} (pw : 0 < W) (mass : W ≤ 2 * Q.M) (zero : Q.slope = 0)
    (scalar : ∀ t ∈ Icc Q.l Q.r, ∀ y ∈ closedStrip Q t,
      magnitude tile δ Q.d (y, t) = |sectionAngle tile δ Q.d (y, t)|)
    (y : ℝ → ℝ) (inside : ∀ t, y t ∈ closedStrip Q t) :
    (∫⁻ t in Icc R.first R.last,
      ENNReal.ofReal |magnitude tile δ Q.d (y t,t) - uncut Q R t|) ≤
      ENNReal.ofReal ((2 * W + 2) * C * Q.budget / W) := by
  have cont : Continuous (profileError Q R C) :=
    (continuous_const.mul (row_cont data.toBasic C)).add (continuous_patch_error data hd hp)
  have nn (t) : 0 ≤ profileError Q R C t :=
    add_nonneg (mul_nonneg (by norm_num) (row_nn Q nc t)) (abs_nonneg _)
  apply le_trans _ (ENNReal.ofReal_le_ofReal ((le_div_iff₀' pw).mpr
    (profile_total data hd hp hs nc grad pw mass)))
  rw [ofReal_integral_eq_lintegral_ofReal cont.integrableOn_Icc (ae_of_all _ nn)]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have time := extends_time data ht
  exact ENNReal.ofReal_le_ofReal (profile_error data.toBasic hd hp grad zero time (inside t)
    (scalar t time _ (inside t)) R)

end SquarePacking.WastedSpace.SharpWaste.Spans
