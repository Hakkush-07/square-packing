module

public import SquarePacking.WastedSpace.SharpWaste.Spans.PatchLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Variation of the window mean in both directions

The mean is taken on the translated support of the weight. Its change
over a slab and its pointwise error use the same density.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

variable {ι : Type} {tile : ι → UnitSquare} {δ ρ η κ B H C : ℝ}
    {Q : Tube tile δ} {R : Work}

def gradDensity (tile : ι → UnitSquare) (d : TransportDirection) (C : ℝ) (p : Point) :=
  C * windowDensity tile (d.physical p)

def rowCost (Q : Tube tile δ) (C t : ℝ) :=
  ∫ y in closedStrip Q t, gradDensity tile Q.d C (y,t)

theorem directional_gradients :
    ∃ C > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → ∀ d : TransportDirection, ∀ p,
        ‖fderiv ℝ (sectionAngle tile δ d) p‖ ≤ gradDensity tile d C p := by
  obtain ⟨C,pc,bound⟩ := field_gradients
  refine ⟨C,pc,?_⟩
  intro ι tile hd δ hp hs d p
  apply ContinuousLinearMap.opNorm_le_bound _ (by
    unfold gradDensity; exact mul_nonneg pc.le ENNReal.toReal_nonneg)
  intro u
  rw [Real.norm_eq_abs,sectionAngle_rate hd hp d,← Real.norm_eq_abs]
  apply ((fderiv ℝ (signedField tile δ) (d.physical p)).le_opNorm (d.physical u)).trans
  rw [d.physical.norm_map]
  exact mul_le_mul_of_nonneg_right ((bound tile hd hp hs _).1.trans
    (mul_le_mul_of_nonneg_left (wasteAt_le_windowDensity ..) pc.le)) (norm_nonneg _)

theorem section_speed
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (d : TransportDirection)
    (p : Point) : ‖d.sectionVelocity (capVelocity tile δ) p‖ ≤ 1 := by
  have h := ((field_regular hd hp hs).2.2 (d.physical p)).2.trans
    (by linarith [Real.pi_le_four] : 2 * δ ≤ 1)
  cases d <;> simpa [TransportDirection.sectionVelocity, TransportDirection.physical] using h

theorem continuous_density (tile : ι → UnitSquare) (d : TransportDirection) (C : ℝ) :
    Continuous (gradDensity tile d C) :=
  continuous_const.mul ((continuous_hole_charge _ 200).comp d.physical.continuous)

theorem row_cont (basic : Q.Basic) (C : ℝ) : Continuous (rowCost Q C) :=
  continuous_swept Q.F (continuous_density tile Q.d C) basic.order

theorem row_nn (Q : Tube tile δ) (nc : 0 ≤ C) (t : ℝ) : 0 ≤ rowCost Q C t :=
  integral_nonneg fun _ => mul_nonneg nc ENNReal.toReal_nonneg

theorem row_integral (Q : Tube tile δ) {l r : ℝ} (lr : l ≤ r) (C : ℝ) :
    (∫ t in Icc l r, rowCost Q C t) =
      Restart.swept Q.F (gradDensity tile Q.d C) Q.a Q.b l r := by
  rw [Restart.swept,intervalIntegral.integral_of_le lr,← integral_Icc_eq_integral_Ioc]
  rfl

theorem extends_time (data : Q.Ready R ρ η κ B H) :
    Icc R.first R.last ⊆ Icc Q.l Q.r :=
  Icc_subset_Icc (by linarith [data.start]) (by linarith [data.stop])

theorem row_total (data : Q.Ready R ρ η κ B H) (nc : 0 ≤ C) :
    (∫ t in Icc R.first R.last, rowCost Q C t) ≤ C * Q.budget := by
  have lr : Q.l ≤ Q.r := by linarith [data.time]
  apply (setIntegral_mono_set (row_cont data.toBasic C).integrableOn_Icc
    (ae_of_all _ (row_nn Q nc)) (Filter.Eventually.of_forall (extends_time data))).trans_eq
  rw [row_integral Q lr,Tube.budget,← swept_multiple]
  rfl

def uncut (Q : Tube tile δ) (R : Work) := patched R.centers Q.discrepancy

def patchError (Q : Tube tile δ) (R : Work) (t : ℝ) :=
  |uncut Q R t - Q.discrepancy t|

theorem patch_total (data : Q.Ready R ρ η κ B H)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (nc : 0 ≤ C) (grad : ∀ p,
      ‖fderiv ℝ (sectionAngle tile δ Q.d) p‖ ≤ gradDensity tile Q.d C p) :
    (∫ t in Icc R.first R.last, Q.M * patchError Q R t) ≤ C * Q.budget := by
  have cf := sectionAngle_smooth hd hp Q.d
  have cm : Continuous Q.mean := continuous_wallMean _ _ data.weight.toSectionWeight cf.continuous
  have cp : Continuous Q.discrepancy := (cm.sub continuous_const).abs
  refine le_trans (patch_loss data.slabs data.left data.right cp data.weight.pos
    (row_cont data.toBasic C) (row_nn Q nc) ?_) (row_total data nc)
  intro c hc x hx y hy
  have sub := (included_mem hc).2.trans (extends_time data)
  apply (abs_abs_sub_abs_le_abs_sub ..).trans
  rw [sub_sub_sub_cancel_right,slab,row_integral Q (by linarith : c - 1 / 8 ≤ c + 1 / 8)]
  obtain ⟨_,_,regular⟩ := packing_flow
  apply wall_mean_change Q.F (regular tile hd hp hs Q.d).1.continuous
    (section_speed hd hp hs Q.d) cf (continuous_density ..) grad data.weight.toSectionWeight
    data.order _ hx hy
  intro t ht
  exact le_sub_iff_add_le'.mp (data.room t (sub ht))

end SquarePacking.WastedSpace.SharpWaste.Spans
