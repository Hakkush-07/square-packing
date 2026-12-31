module

public import SquarePacking.SquareCovering.Sharp.Neighborhood
public import SquarePacking.SquareCovering.Sharp.WindowMass
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! # Pay for a moving test box with its neighboring labels -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste Rigidity.Current

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s r H R S B x a u : ℝ}
  {d : TransportDirection} {F : TransverseFlow (d.sectionVelocity (speed t L δ)) s}
  {D : ℝ → ℝ}

/-- A whole box inside the strip costs at most the integrated transport
bound of its entering labels. This also pays for the layers of an overlap. -/
theorem TransportBound.box_mass (budget : TransportBound t L δ H d F r D)
    (cv : ContDiff ℝ 1 (d.sectionVelocity (speed t L δ))) (ps : 0 < S)
    (pr : 0 < R) (times : Icc (u - R) (u + R) ⊆ Icc s r)
    (charge : (∫ y in Icc (x - S) (x + S), D y) ≤ B)
    (motion : ∀ v ∈ Icc (u - R) (u + R), |F.position v x - a| + R + B ≤ S) :
    (∫ p in box (d.physical (a, u)) R, density t L 12 p) ≤ B := by
  let w := density t L 12 ∘ d.physical
  have cw : Continuous w := (continuous_density ..).comp d.physical.continuous
  have nn (p) : 0 ≤ w p := ENNReal.toReal_nonneg
  have lr := (times (show u ∈ Icc (u - R) (u + R) from ⟨by linarith, by linarith⟩))
  have ab : x - S ≤ x + S := by linarith
  have sub : box (a, u) R ⊆ sweptRegion F (x - S) (x + S) s r := by
    intro p hit
    have ht := times hit.2
    have inside := budget.covers (x := x) (R := R) (a := a) (S := S) cv ht ps
      ((add_le_add le_rfl charge).trans (motion p.2 hit.2))
    rw [section_image F] at inside
    exact ⟨ht, inside hit.1⟩
  obtain ⟨ii, eq⟩ := label_mass F cv cw (x - S) (x + S) (lr.1.trans lr.2)
  have price := (integral_mono ii budget.integrable.integrableOn budget.mass).trans charge
  rw [eq] at price
  have change := (physical_preserves d).setIntegral_preimage_emb (physical_emb d)
    (density t L 12) (box (d.physical (a, u)) R)
  rw [physical_box] at change
  rw [← change]
  change (∫ p in box (a, u) R, w p) ≤ B
  have nb := (swept_nonneg F nn _ _ (lr.1.trans lr.2)).trans price
  rw [← ENNReal.ofReal_le_ofReal_iff nb,
    ofReal_integral_eq_lintegral_ofReal (cw.continuousOn.integrableOn_compact (compact_box _ _))
      (ae_of_all _ nn)]
  apply (lintegral_mono' (Measure.restrict_mono sub le_rfl) (le_refl _)).trans
  rw [swept_integral F cw nn ab (lr.1.trans lr.2)]
  exact ENNReal.ofReal_le_ofReal price

/-- The estimate is simultaneous at all times in the interior. The unit
padding absorbs the change from the sum of phases to the unit character. -/
theorem moving_box (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hk : 0 ≤ K) (h : Control t L (fun p => K * density t L 12 p))
    (hp : 0 < δ) (hd : δ ≤ 1 / 4) (ph : 0 < H) (hh : H ≤ δ / 4)
    (budget : TransportBound t L δ H d F r D)
    (entry : ∀ y ∈ Icc 0 L, D y ≤ H → fullPhase d (complete t L) (y, s) = 1)
    (ps : 0 < S) (pr : 0 < R) (room : 2 * (R + 1) + B ≤ S)
    (inside : Icc (x - S) (x + S) ⊆ Icc 0 L)
    (times : Icc (u - (R + 1)) (u + (R + 1)) ⊆ Icc s r)
    (charge : (∫ y in Icc (x - S) (x + S), D y) ≤ B) :
    FlatAt t L d (d.physical (F.position u x, u)) R
      (flatError (sourceFactor K) R H B + 2 * B) := by
  have hs : δ ≤ Real.pi / 8 := by linarith [Real.pi_gt_three]
  have hc : H ≤ slopeCutoffAngle := by unfold slopeCutoffAngle; linarith [Real.pi_gt_three]
  have motion (v) (hv : v ∈ Icc (u - (R + 1)) (u + (R + 1))) :
      |F.position v x - F.position u x| + (R + 1) + B ≤ S := by
    have move := (F.lipschitz_trajectory (L := 1) (fun p =>
      (velocity_norm t L hp d p).trans (by rw [NNReal.coe_one]; linarith)) x).dist_le_mul v u
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at move
    have dt : |v - u| ≤ R + 1 := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
    linarith only [move, dt, room]
  have sub : Icc (u - R) (u + R) ⊆ Icc (u - (R + 1)) (u + (R + 1)) :=
    Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨b, nb, flat⟩ := flat_box c hl hk h hp hs ph hc budget entry ps pr inside
    (sub.trans times) charge (a := F.position u x) fun v hv => by linarith only [motion v (sub hv)]
  have mass := budget.box_mass (flow c hl h hp hs d).1 ps (by positivity) times charge motion
  exact ⟨b, (compare_box c hl opt d nb (F.position u x, u) R).trans
    (add_le_add flat (mul_le_mul_of_nonneg_left mass (by norm_num)))⟩

end SquarePacking.SquareCovering.Sharp
