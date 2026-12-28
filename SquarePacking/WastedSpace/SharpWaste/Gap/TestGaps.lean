module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Local
public import SquarePacking.WastedSpace.SharpWaste.Gap.Unused
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Testing a derivative with gaps of just one normal

The derivative test fixes its width independently of the allocation.
Only its trim is shared. The resulting physical reserve can be paid for
without discarding any variation in the perpendicular family.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter

/-- The contacts seen in Z can pay at most two units from a test point.
No gap of the opposite normal can contain such a payment. -/
def testRegion (d : TransportDirection) (Z : Set Point) (e : TransportDirection) :=
  {p ∈ Metric.cthickening 2 (d.physical '' Z) | e = d}

theorem cover_test_gaps {ι : Type*} {tile : ι → UnitSquare} {η : ℝ}
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (F : Family tile η) {d : TransportDirection} {Z : Set Point}
    (sel : ∀ k ∈ F.keys, SmoothUse (testWindows d Z) tile k) :
    GapCover tile η F.holes (testRegion d Z) := by
  intro k c w p valid paid h
  obtain ⟨l,hl,mem⟩ := mem_iUnion₂.mp h
  obtain rfl := Contact.unique hd (valid.hole hd paid).1 ((F.valid l hl).hole hd mem).1
  obtain ⟨_,z,near,⟨inside,eq⟩,_⟩ := sel k hl
  subst d
  refine ⟨Metric.mem_cthickening_of_dist_le p z _ _ ?_ ?_,rfl⟩
  · exact ⟨_,inside,k.normal.physical.apply_symm_apply z⟩
  rw [dist_comm]
  exact payment_distance valid near paid

/-- A finite one-normal test. The uncovered set A is chosen after the
field and the test region. Every valid contact paying into A has the
tested normal, even if its width differs from that of the test. -/
theorem test_gaps {ε : ℝ} (pe : 0 < ε) :
    ∃ u > (0 : ℝ), ∀ {n : ℕ} {L δ η R : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
    0 < η → 384 * η ≤ u → 0 < δ → δ ≤ Real.pi / 8 → δ ≤ u * η →
    ∀ (g : UnitSquare → ℝ) (d : TransportDirection) (Z : Set Point),
    MeasurableSet Z → (∀ p ∈ Z, ‖p‖ ≤ R) →
    (∀ p ∈ Z, ∀ i, (disk (d.physical p) 1 ∩ (P.pinwheelCompletion i).openTile).Nonempty →
      g (P.pinwheelCompletion i) = Real.tan (signedCap δ (P.pinwheelCompletion i))) →
    (∀ i, (P.pinwheelCompletion i).inclination ≤ η / 64) →
    ∃ A : Set Point, MeasurableSet A ∧ A ⊆ (⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ ∧
      GapCover P.pinwheelCompletion η A (testRegion d Z) ∧
      velocityMass P.pinwheelCompletion g d Z ≤
        ENNReal.ofReal (2 / u ^ 2) * volume A + ENNReal.ofReal (ε / 2 * P.waste) := by
  obtain ⟨A,pa,osc⟩ := local_oscillation
  obtain ⟨M,pm,rate⟩ := rate_bound
  obtain ⟨C,pc,compare⟩ := normal_comparison
  obtain ⟨u,pu,su,cut⟩ := test_width pa pm pc pe
  refine ⟨u,pu,?_⟩
  intro n L δ η R P hl ph sh pd hs sd g d Z mz bd agree tilt
  have acc : Accuracy 1 u η 0 :=
    ⟨zero_lt_one,le_rfl,pu,su,ph,by linarith,le_rfl,by norm_num⟩
  have hd := P.pinwheelCompletion_disjoint hl hl
  obtain ⟨F,sel,big,cov⟩ := test_family hd Z d bd (fun _ _ _ _ i _ => tilt i) u
  obtain ⟨sub,vol⟩ := F.volume_eq hd
  refine ⟨F.holes,F.measurable,sub,cover_test_gaps hd F sel,?_⟩
  have nn := localLoss_nn pa.le pm.le (le_refl 0) pu ph pd
  have est := test_price (δ := δ) hl F d Z mz _ nn (fun p h => by
    have test := (cov p h).derivative acc hd pd pm.le rate
      (mul_nonneg pa.le (wasteAt_nonneg ..)) (osc _ hd pd hs d p)
    apply test.trans_eq
    unfold Family.price localLoss
    ring)
  have bound := (compare P hl pd hs g d Z mz agree).trans (add_le_add est le_rfl)
  have jumps : F.jumps δ ≤ 2 / u ^ 2 * F.total := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < u ^ 2),mul_comm]
    exact F.long_charge hd δ pu.le big
  have nw := P.waste_nonneg hl hl
  have err := mul_le_mul_of_nonneg_right (cut ph sh pd sd) nw
  have nj : 0 ≤ F.jumps δ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply bound.trans
  rw [vol,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity)
    (by positivity)]
  apply le_trans _ ENNReal.ofReal_add_le
  apply ENNReal.ofReal_le_ofReal
  linarith only [err,jumps]

end SquarePacking.WastedSpace.SharpWaste.Gap
