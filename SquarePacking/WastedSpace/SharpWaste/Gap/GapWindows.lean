module

public import SquarePacking.WastedSpace.SharpWaste.Gap.GapExit
public import SquarePacking.WastedSpace.SharpWaste.Gap.GapPrice
public import SquarePacking.WastedSpace.SharpWaste.Gap.CoarseBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cubic variation across all missing strips on the outward side -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {p q S η y B τ a : ℝ}
variable {side : Bool} {l u t short E v e b allowance : ℝ} {g stride d : ℕ}
    {ok : ℝ → Prop}
    (Msh : BandMesh f R false side p q y l u B (η * x ^ 24) (τ * x ^ 12) t
      short S η E g stride (stride * d) v e (a / x ^ 12) b allowance ok)

open CoverGrid

namespace BandMesh

open scoped Interval

variable {pad w radius err W β : ℝ} {k' : ℕ}

/-- Windows on the outward side stay in the half-plane of the strip
estimate. A high initial reading costs only its part of the deleted width. -/
theorem gap_phase {sign H θ ε : ℝ}
    (ready : Ready P δ x p a S η τ radius err W pad d k')
    (hl : 0 ≤ L) (size : L = x ^ 30) (hs : δ ≤ slopeCutoffAngle) (eq : |β| = p)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β) (hy : y ∈ Icc 0 L)
    (str : StripControl P (f false).flow x y sign H θ ε)
    (thin : Thin Msh.gaps Msh.gapStart Msh.gapEnd x H θ)
    (outward : ∀ z ∈ insideSpan L y side, sign * (z - y) ≤ 0)
    (nh : 0 ≤ H) (time : τ ∈ Ioc 0 (1 / ((stride * d : ℕ) * a)))
    (off : Msh.OffReadings (4 * a / x ^ 12)) (pw : 0 < w)
    (px : 0 < x) (pa : 0 < a) (ps : 0 < S) (pp : 0 < p)
    (tilt : p * x ^ 6 ≤ 2 * √(2 * a)) (pk : 0 < stride) (pd : 0 < d)
    (pb : 0 < b) (sb : b ≤ 1) (window : w ≤ 2 * b ^ 2 * x ^ 12 / a)
    (ne : 0 ≤ ε) (na : 0 ≤ η) (low : lowPrice a S ε η x d ≤ b)
    (large : 25600 * √(2 * a) * S ≤ b * x ^ 6)
    (flux : (∫⁻ t, lineFlux (returnVelocity P δ) t) ≤ ENNReal.ofReal (x ^ 24)) :
    (∑ i ∈ Msh.gaps, Msh.windowVariation pad w i (i+1) (phaseSource P β δ)) ≤
      ENNReal.ofReal (3 * b ^ 3 * x ^ 24) := by
  let F := (f true).flow
  let G := (f false).flow
  let c := Msh.labelsAt
  let A := fun i => Msh.endOff pad w i (i+1)
  let X := fun i => windowPoints w (A i)
  have pair : TransversePair F G := matched_transverse f hl
    ((shape.1.trans_le shape.2.1).trans_le shape.single.1) hs false
  have ma (i) : MeasurableSet (A i) := Msh.endOff_measurable pair pw.le _ _ _
  have mx (i) : MeasurableSet (X i) := windowPoints_measurable (ma i) pw.le
  have path (i z) (hz : leafX F G (c i) z ∈ X i)
      (u) (hu : u ∈ uIoc (leafTime F G (c i) z) (leafTime F G (c (i+1)) z)) :
      ‖(F.sectionPath z u).swap‖ ≤ L ∧ sign * (F.position u z - y) ≤ H * x ^ 12 := by
    obtain ⟨inBox,here⟩ := Msh.endOff_path ready hl hs eq shape hy i (i+1) w z hz u
      (uIoc_subset_uIcc hu)
    refine ⟨?_,(outward _ here).trans (by positivity)⟩
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
    exact ⟨(abs_of_nonneg inBox.2.1).trans_le inBox.2.2,
      (abs_of_nonneg inBox.1.1).trans_le inBox.1.2⟩
  have sub : Msh.gaps ⊆ Finset.range Msh.nodes.m := Finset.sdiff_subset
  have mask := Msh.mask_width px pa pk (Nat.mul_pos pk pd) time.1.le time.2 rfl rfl _ sub
  have endpt (i) := Msh.endOff_ends ready hl hs eq shape hy i (i+1) w
  have drift := Msh.missing_drift pair str thin shape hl hs ne (by rwa [eq] :
    |β| * x ^ 6 ≤ 2 * √(2*a)) nh pw off (fun i _ => ma i) (fun i _ => mx i)
    (fun _ _ z hz t ht => ⟨z,hz,t,ht,rfl⟩)
    (fun i _ => Msh.gapExit_start ready hl hs eq shape hy i w)
    (fun i _ => (endpt i).2) (fun i _ => path i) mask
  rw [eq] at drift
  have small : p ≤ π := by
    unfold slopeCutoffAngle at hs
    linarith [shape.2.2.1,pi_pos]
  have count : (Msh.gaps.card : ℝ) ≤ Msh.nodes.m :=
    Nat.cast_le.mpr ((Finset.card_le_card sub).trans_eq (Finset.card_range _))
  have points (i) (_ : i ∈ Msh.gaps) : volume (X i) ≤ ENNReal.ofReal (x ^ 30) := by
    apply (measure_mono (endpt i).1).trans
    rw [Real.volume_Icc,sub_zero,size]
  exact drift.trans (gap_drift_price pa ps ne na px pp tilt window
    (count.trans (Msh.fine_count px pk pd)) (fun i _ => Msh.endOff_width pad w i (i+1))
    points flux (gap_end_price pa ps px pp small pb sb tilt (Msh.gapExit_budget pair)) low large)

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
