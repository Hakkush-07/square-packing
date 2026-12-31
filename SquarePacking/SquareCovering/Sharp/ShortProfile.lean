module

public import SquarePacking.SquareCovering.Sharp.RegionCost
public import SquarePacking.SquareCovering.Sharp.ProfileJumps
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparison on every selected section and the integrated error -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s r U e N T α : ℝ}
    {F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s}
    {Y : Batch e N} {S : Finset Life}
    {I : Finset Life} {σ : ↥I → ℝ} {P : ↥I → WindowProfile}

open WindowProfile

def shortError (F : TransverseFlow (TransportDirection.vertical.sectionVelocity
    (speed t L δ)) s) (σ : ↥I → ℝ) (P : ↥I → WindowProfile) (C : ℝ) (i : ↥I) :=
  (P i).error F i.val.piece.left i.val.piece.right C (σ i)

def shortValue {d : TransportDirection} (F : TransverseFlow (d.sectionVelocity
    (speed t L δ)) s) (σ : ↥I → ℝ) (P : ↥I → WindowProfile) (K : ℝ) (i : ↥I) :=
  (P i).value F i.val.piece.left (σ i) K

/-- An upper estimate everywhere and a lower estimate on the eligible band.
The floor and the common-slope error only enter the lower estimate. -/
theorem short_profiles :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L δ : ℝ},
    Covers t (rect L L) → 0 ≤ L → 0 < δ → δ ≤ Real.pi / 8 →
    ∀ {s r U N T α e J : ℝ}
      {F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s}
      {Y : Batch e N} {S I : Finset Life} {σ : ↥I → ℝ} {P : ↥I → WindowProfile},
      CoverSchedule F r U Y S → Selected F S I σ U α e T → OnLife F P →
      0 < U → 0 ≤ T → 0 < e → (∀ i, U ≤ 4 * (P i).M) →
      (∀ i : ↥I, ∀ z : Point, touches F i.val z → Eligible t L δ (3 * U) α e T z →
        |σ i - signedTilt t L δ z| ≤ J * e) →
      let err := shortError F σ P C
      let V := shortValue F σ P (2 * T * e)
      (∑ i, 3 * U * ∫ v in Icc (P i).work.first (P i).work.last, err i v) ≤
        (6 * U + 12) * C * ((diskArea 200).toReal * (n - L ^ 2 : ℝ)) ∧
      ∀ i, ∀ z : Point, touches F i.val z →
        V i z.2 ≤ ‖vector t L δ z‖ + err i z.2 ∧
        (Eligible t L δ (3 * U) α e T z →
          ‖vector t L δ z‖ ≤ V i z.2 + err i z.2 +
            ((2 * α + 2 * J) * e + (P i).floor / (P i).M)) := by
  obtain ⟨C, pc, bound⟩ := component_gradient
  refine ⟨C, pc, ?_⟩
  intro n t L δ c hl hp hs s r U N T α e J F Y S I σ P schedule sel data pu nt pe mass
    slope err V
  obtain ⟨_, _, ctrl⟩ := mass_control
  have cv := (flow c hl (ctrl hl c) hp hs .vertical).1.continuous
  have grad := bound c hl hp hs .vertical
  constructor
  · let B (i : ↥I) := swept F (density t L 200 ∘ TransportDirection.vertical.physical)
      i.val.piece.left i.val.piece.right i.val.piece.born i.val.stop
    have price : ∑ i, B i ≤ (diskArea 200).toReal * (n - L ^ 2 : ℝ) := by
      apply sum_regions c hl (fun i => by linarith [sel.duration i])
      intro i j x u a b d f
      exact Subtype.ext (schedule.data.separate _ (sel.mem i) _ (sel.mem j) x u ⟨a, b⟩ ⟨d, f⟩)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left price
      (show 0 ≤ (6 * U + 12) * C by positivity))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := (data i).total hp hs cv pc.le grad (half_pos pu) (by linarith [mass i]) (σ i)
    unfold err shortError B
    linarith only [h]
  intro i z hit
  let a := i.val.piece.left
  let Q := P i
  let b := Q.mean F a z.2
  let K := 2 * T * e
  let τ := Q.floor / Q.M
  have avg : |b - signedTilt t L δ z| ≤
      2 * row F i.val.piece.left i.val.piece.right C z.2 :=
    (data i).mean_error hp grad hit.1 hit.2
  have patch : |V i z.2 - comparison K (σ i) τ (abs (b - σ i))| ≤ Q.patch F a (σ i) z.2 :=
    comparison_lipschitz ..
  have eq : err i z.2 = 2 * row F i.val.piece.left i.val.piece.right C z.2 +
      Q.patch F a (σ i) z.2 := rfl
  rw [eq]
  constructor
  · have size : |signedTilt t L δ z| ≤ ‖vector t L δ z‖ := Complex.abs_re_le_norm _
    linarith only [(le_abs_self _).trans patch, (abs_sub_abs_le_abs_sub ..).trans avg, size,
      comparison_upper K (σ i) τ b]
  intro ok
  have h := slope i z hit ok
  have shift := (abs_abs_sub_abs_le_abs_sub ..).trans h
  have gap := abs_sub_le ‖vector t L δ z‖ |signedTilt t L δ z| |σ i|
  rw [abs_sub_comm |signedTilt t L δ z|] at gap
  have gap' := abs_sub_le b (signedTilt t L δ z) (σ i)
  rw [abs_sub_comm (signedTilt t L δ z) (σ i)] at gap'
  have cap : ‖vector t L δ z‖ ≤ K := ok.band.2.trans (by unfold K; nlinarith)
  have nn : 0 ≤ τ := div_nonneg (data i).nonneg (data i).weight.pos.le
  have v := comparison_lower (s := σ i) (L := b) nn cap
  change _ ≤ _ + _ + (_ + τ)
  linarith only [(neg_le_abs _).trans patch, avg, ok.magnitude, h, shift, gap, gap', v]

end SquarePacking.SquareCovering.Sharp
