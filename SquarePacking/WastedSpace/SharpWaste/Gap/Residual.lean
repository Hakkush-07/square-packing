module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ShortContacts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An integrated estimate for the unused normal derivative
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter

variable {ι α : Type*} {tile : ι → UnitSquare} {η δ : ℝ}
    {n : ℕ} {L : ℝ} {P : Packing (Fin n) L L}

def normalMass (tile : ι → UnitSquare) (δ : ℝ) (d : TransportDirection) (Z : Set Point) :=
  ∫⁻ p in Z, ENNReal.ofReal |fderiv ℝ (sectionAngle tile δ d) p (0, 1)|

theorem density_le (F : Family tile η) (δ : ℝ) (d : TransportDirection) :
    (∫ p, F.density δ d p) ≤ F.jumps δ := by
  have nn (u) : 0 ≤ ∫ p, F.density δ u p :=
    integral_nonneg fun p => integral_nonneg (F.lines_nn δ u p)
  rw [← F.two_directions]
  cases d
  · exact le_add_of_nonneg_right (nn _)
  · exact le_add_of_nonneg_left (nn _)

/-- For a scalar price majorizing the normal derivative on Z, only
one copy of the local waste integral is needed. -/
theorem test_price (hl : 0 ≤ L) (F : Family P.pinwheelCompletion η)
    (d : TransportDirection) (Z : Set Point) (mz : MeasurableSet Z)
    (loss : ℝ) (nl : 0 ≤ loss)
    (price : ∀ p ∈ Z, |fderiv ℝ (sectionAngle P.pinwheelCompletion δ d) p (0, 1)| ≤
      F.price δ loss d p) :
    normalMass P.pinwheelCompletion δ d Z ≤
      ENNReal.ofReal (F.jumps δ + loss * ((diskArea 10).toReal * P.waste)) := by
  have vol := P.volume_pinwheelCompletion_uncovered hl
  have fin := vol.trans_ne ENNReal.ofReal_ne_top
  obtain ⟨ig,cost⟩ := F.integral_price fin δ loss d
  rw [(integral_wasteAt _ fin).2,vol,ENNReal.toReal_ofReal (P.waste_nonneg hl hl)] at cost
  refine le_trans (b := ∫⁻ p, ENNReal.ofReal (F.price δ loss d p)) ?_ ?_
  · exact (setLIntegral_mono' mz (fun p hp => ENNReal.ofReal_le_ofReal
      (price p hp))).trans (setLIntegral_le_lintegral _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal ig (ae_of_all _ (F.price_nn δ nl d)),cost]
  exact ENNReal.ofReal_le_ofReal (add_le_add (density_le F δ d) le_rfl)

open Classical in
/-- The unused normal estimate. First fix a small test width ρ.
At fixed ρ, saturating the original charges kills the first term.
The error factor tends to zero with ρ, η and δ/η. Opposite normals
can use the same region. Only a repeated contact key is forbidden. -/
theorem residual_bound :
    ∃ A M : ℝ, 0 < A ∧ 0 < M ∧
    ∀ {α : Type*} {n : ℕ} {L η δ τ ρ κ u R : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
    ∀ (W : Windows α) (D G : Family P.pinwheelCompletion η),
    (∀ k ∈ D.keys, ∃ i t, SlabUse W P.pinwheelCompletion k i t) →
    (∀ k ∈ G.keys, SmoothUse W P.pinwheelCompletion k) →
    0 ≤ u → (∀ k ∈ G.keys, u ≤ G.width k) → Accuracy τ ρ η κ →
    0 < δ → δ ≤ Real.pi / 8 → ∀ (d : TransportDirection) (Z : Set Point),
    MeasurableSet Z → (∀ p ∈ Z, ‖p‖ ≤ R) →
    (∀ p ∈ Z, ∀ x ∈ side p.1, ∀ i, touch P.pinwheelCompletion d p x i →
      (P.pinwheelCompletion i).inclination ≤ η / 64) →
    (∀ k ∈ D.keys ∪ G.keys, ¬ SmoothUse (testWindows d Z) P.pinwheelCompletion k) →
    normalMass P.pinwheelCompletion δ d Z ≤ ENNReal.ofReal
      ((2 * P.waste - (2 * D.total + u ^ 2 * G.jumps δ)) / ρ ^ 2 +
        localLoss A M 0 ρ η δ * ((diskArea 10).toReal * P.waste)) := by
  obtain ⟨A,ha,osc⟩ := local_oscillation
  obtain ⟨M,hm,bd⟩ := rate_bound
  refine ⟨A,M,ha,hm,?_⟩
  intro α n L η δ τ ρ κ u R P hl W D G slabs smooth pu long acc hp hs d Z mz bound tilt out
  have hd := P.pinwheelCompletion_disjoint hl hl
  obtain ⟨F,sel,big,cov⟩ := test_family hd Z d bound tilt ρ
  have dis : Disjoint F.keys (D.keys ∪ G.keys) :=
    Finset.disjoint_left.mpr (fun _ hk hu => out _ hu (sel _ hk))
  obtain ⟨a,b⟩ := Finset.disjoint_union_right.mp dis
  have miss := disjoint_union_right.mpr ⟨independent hd F D a,independent hd F G b⟩
  obtain ⟨sub,vol⟩ := F.volume_eq hd
  have joint := joint_with_reserve hl W D G slabs smooth δ pu long F.holes F.measurable sub miss
  rw [vol,ENNReal.toReal_ofReal (F.nonneg hd)] at joint
  have pr := acc.split
  have jumps : F.jumps δ ≤ (2 * P.waste - (2 * D.total + u ^ 2 * G.jumps δ)) / ρ ^ 2 := by
    rw [le_div_iff₀ (by positivity : 0 < ρ ^ 2)]
    linarith only [joint,F.long_charge hd δ pr.le big]
  have nn := localLoss_nn ha.le hm.le (le_refl 0) pr acc.trim hp
  apply le_trans _ (ENNReal.ofReal_le_ofReal (add_le_add jumps le_rfl))
  apply test_price hl F d Z mz _ nn
  intro p h
  have test := (cov p h).derivative acc hd hp hm.le bd
    (mul_nonneg ha.le (wasteAt_nonneg ..)) (osc _ hd hp hs d p)
  apply test.trans_eq
  unfold Family.price localLoss
  ring

end SquarePacking.WastedSpace.SharpWaste.Gap
