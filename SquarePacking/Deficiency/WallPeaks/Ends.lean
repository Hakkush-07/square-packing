module

public import SquarePacking.Deficiency.WallPhase.Ends
public import SquarePacking.WastedSpace.SharpWaste.Gap.LowWindow
public import SquarePacking.WastedSpace.SharpWaste.Spans.PeakSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The long profile at either sampled endpoint

A margin of four in the column estimate also covers the times
used to interpolate a patch at the endpoint. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPeaks

open WastedSpace.SharpWaste

open Spans Charging WallPhase

variable {n : ℕ} {L δ d k σ η x p μ : ℝ} {P : Packing (Fin n) L L}
    {dir : TransportDirection} {J A : Set ℝ}

private theorem margin {ι : Type} {tile : ι → UnitSquare}
    (col : Column tile dir δ d L k σ x J A)
    {t : ℝ} (near : |t - x| ≤ 1 / 4) (z : ℝ) :
    Gap.lowNear tile (k * d) 1 (dir.physical (z,t)) := by
  intro i u hu close
  apply col.margin z i
  refine ⟨u,?_,(tile i).openTile_subset_closedTile hu⟩
  rw [show (across dir).physical (x,z) = dir.physical (z,x) by cases dir <;> rfl]
  have a : dist u (dir.physical (z,x)) ≤ 3 / 2 := by
    apply (dist_triangle _ (dir.physical (z,t)) _).trans
    rw [dist_comm u,dir.physical.isometry.dist_eq]
    have v : dist (z,t) (z,x) ≤ 1 / 4 := by
      rw [Prod.dist_eq,dist_self,Real.dist_eq,max_eq_right (abs_nonneg _)]
      exact near
    linarith
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at a
  let e := Complex.equivRealProdCLM.symm
  change dist (e _) (e _) < _
  rw [dist_eq_norm]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    ((add_le_add a.1 a.2).trans_lt (by norm_num))

theorem endpoint (data : Endpoint P.pinwheelCompletion dir δ d L k σ η x p J A)
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (nk : 0 ≤ k * d) (bd : k * d ≤ δ) (low : 3 * (k * d) ≤ μ)
    {Q : Tube P.pinwheelCompletion δ} (basic : Q.Basic) (axis : Q.d = dir)
    (slope : Q.slope = 0) (R : Work) :
    Q.clipped R x ≤ μ := by
  have nm : 0 ≤ μ := by linarith
  have nf := div_nonneg basic.floor basic.weight.pos.le
  rcases data with ⟨out,_⟩ | ⟨col,_⟩
  · have far : x ≤ -2 ∨ L + 2 ≤ x := by rcases out with a|a <;> [left;right] <;> linarith
    rw [Tube.clipped,Tube.patched_zero hl hp hs far,slope,sub_zero,abs_zero,cut,
      max_eq_right (sub_nonpos.mpr nf)]
    exact nm
  have hd := P.pinwheelCompletion_disjoint hl hl
  have small (t) (near : |t - x| ≤ 1 / 4) : |Q.mean t| ≤ k * d := by
    let f := fun z => sectionAngle P.pinwheelCompletion δ Q.d (Q.F.position t Q.a + z,t)
    have cf : Continuous f := (sectionAngle_smooth hd hp Q.d).continuous.comp
      ((continuous_const.add continuous_id).prodMk continuous_const)
    change |weightedMean Q.w Q.D Q.M f| ≤ k * d
    rw [← sub_zero (weightedMean ..)]
    apply basic.weight.toSectionWeight.error cf
    intro z _
    rw [sub_zero]
    apply Gap.local_reading hd hs nk bd
    exact (show ∀ a : ℝ, Gap.lowNear P.pinwheelCompletion (k*d) 1 (Q.d.physical (a,t))
      from fun a => by rw [axis]; exact margin col near a) _
  have up := Gap.patched_low Q R x small
  rw [slope,sub_zero,abs_zero,sub_zero] at up
  rw [Tube.clipped,cut]
  exact max_le (by linarith [(abs_le.mp up).2]) nm

end SquarePacking.Deficiency.WallPeaks
