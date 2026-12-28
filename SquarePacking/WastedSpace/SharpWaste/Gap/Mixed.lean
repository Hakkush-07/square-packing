module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Unused
public import SquarePacking.WastedSpace.SharpWaste.ThreeAngles.RawError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Measuring the region where the two kinds of tiles meet
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter ThreeAngles

/-- A disk containing both a high and a low point must contain a
transition of the continuous smoothed magnitude. This avoids counting
chains of unit cells individually. -/
def Mixed {ι : Type} (tile : ι → UnitSquare) (t P r : ℝ) (z : Point) :=
  (∃ i, (tile i).inclination ≤ t ∧ (disk z r ∩ (tile i).closedTile).Nonempty) ∧
  ∃ j, (tile j).inclination = P ∧ (disk z r ∩ (tile j).closedTile).Nonempty

theorem mixed_waste :
    ∃ C > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
    ∀ {δ t P r : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → 0 ≤ t → SingleHigh tile δ t P →
      ∀ z, Mixed tile t P r z →
      P - t ≤ C * (localWaste (⋃ i, (tile i).closedTile)ᶜ (r + 10) z).toReal := by
  obtain ⟨A,pa,near⟩ := exists_capField_error
  obtain ⟨B,pb,raw⟩ := raw_error
  refine ⟨2 * A + B,by positivity,?_⟩
  intro ι tile hd δ t P r hp hs nt sep z mix
  obtain ⟨⟨i,lo,a,az,ai⟩,j,hi,b,bz,bj⟩ := mix
  let U := (⋃ i, (tile i).closedTile)ᶜ
  let W := (localWaste U (r + 10) z).toReal
  have nw : 0 ≤ W := ENNReal.toReal_nonneg
  have dom (x) (hx : x ∈ disk z r) : wasteAt tile x ≤ W := by
    refine ENNReal.toReal_mono (localWaste_ne_top _ _ _) (measure_mono ?_)
    rintro y ⟨hy,nu⟩
    refine ⟨?_,nu⟩
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add hy hx).trans_eq (add_comm 10 r))
  let f := fun x => ‖capField tile δ x‖
  have point (k) (x) (hx : x ∈ disk z r) (mem : x ∈ (tile k).closedTile) :
      |f x - (tile k).inclination| ≤ A * W := by
    have le : (tile k).inclination ≤ δ :=
      (sep.2.2 k).elim (fun h => (h.trans sep.2.1).trans sep.1) (fun h => h.trans_le sep.1)
    have er := (abs_norm_sub_norm_le _ _).trans (near tile hd hp hs k x mem)
    rw [norm_capVector hp hs,min_eq_left le] at er
    exact er.trans (mul_le_mul_of_nonneg_left (dom x hx) pa.le)
  change P - t ≤ (2 * A + B) * W
  by_contra! gap
  have aa : f a ≤ (t + P) / 2 := by
    linarith [abs_le.mp (point i a az ai),mul_nonneg pb.le nw]
  have bb : (t + P) / 2 ≤ f b := by
    linarith [abs_le.mp (point j b bz bj),mul_nonneg pb.le nw]
  have conn : IsPreconnected (disk z r) :=
    ((convex_ball (Complex.equivRealProdCLM.symm z) r).linear_preimage
      Complex.equivRealProdCLM.symm.toLinearMap).isPreconnected
  obtain ⟨y,hy,eq⟩ := conn.intermediate_value₂ az bz
    (show ContinuousOn f _ from (field_regular hd hp hs).1.norm.continuousOn)
    (continuousOn_const (c := (t + P) / 2)) aa bb
  obtain ⟨θ,_,alt,_,e⟩ := raw tile hd hp hs nt sep y
  change f y = (t + P) / 2 at eq
  change 2 * |f y - θ| ≤ _ at e
  rcases alt with l|l <;>
    linarith only [gap,eq,e,l,le_abs_self (f y - θ),neg_le_abs (f y - θ),
      mul_nonneg pa.le nw,mul_le_mul_of_nonneg_left (dom y hy) pb.le]

end SquarePacking.WastedSpace.SharpWaste.Gap
