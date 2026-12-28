module

public import SquarePacking.WastedSpace.SharpWaste.Gap.OrdinaryScale
import Mathlib.Tactic.Linarith

/-! # The low-phase estimate on the same ordinary windows -/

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

open CoverGrid FourAngles

open scoped Interval

namespace BandMesh

variable {pad w radius err W β width : ℝ} {i k' : ℕ} {U : Set ℝ}

theorem ordinary_separated {I : Finset ℕ} (sub : I ⊆ Msh.nodes.wholeStarts) :
    SeparatedSteps I Msh.labelsAt (fun i => Msh.labelsAt (i + g)) := by
  have apart (i j) (hi : i ∈ I) (hj : j ∈ I) (lt : i < j) : i + g ≤ j := by
    by_contra! near
    have h := Msh.nodes.whole_injective (sub hi) (sub hj) (j := j - i) (l := 0)
      (by omega) (by omega) (by omega)
    exact lt.ne h
  intro i hi j hj ne
  rcases Msh.ordered with up|down
  · simp only [max_eq_right (up (Nat.le_add_right _ _)),min_eq_left (up (Nat.le_add_right _ _))]
    exact (lt_or_gt_of_ne ne).imp (fun h => up (apart _ _ hi hj h))
      (fun h => up (apart _ _ hj hi h))
  simp only [max_eq_left (down (Nat.le_add_right _ _)),min_eq_right (down (Nat.le_add_right _ _))]
  exact (lt_or_gt_of_ne ne).symm.imp (fun h => down (apart _ _ hj hi h))
    (fun h => down (apart _ _ hi hj h))

/-- Over each retained window, the height at the observation column
controls the entire curved leaf by the speed bound. -/
theorem padded_band (ready : Ready P δ x p a S η τ radius err W pad d k')
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (eq : |β| = p)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β) (hy : y ∈ Icc 0 L)
    (i j : ℕ) (w : ℝ) :
    let F := (f true).flow
    let G := (f false).flow
    let c := Msh.labelsAt
    ∀ z, leafX F G (c i) z ∈ windowPoints w (Msh.paddedStarts pad w i j) →
      ∀ t ∈ uIoc (leafTime F G (c i) z) (leafTime F G (c j) z),
        |t - l| ≤ u - l + 4 * p * L := by
  intro F G c z hz t ht
  have pair : TransversePair F G := matched_transverse f hl
    ((shape.1.trans_le shape.2.1).trans_le shape.single.1) hs false
  obtain ⟨z₀,keep,dt,delta,hit⟩ := hz
  have path := Msh.padded_path hy hl hs shape ready.size.speed ready.small
    (by rw [eq]; exact ready.tilt) (zero_le_one.trans ready.size.tall) keep delta
  dsimp only at path
  rw [hit,pair.leaf_label] at path
  have slow (q) : |TransportDirection.horizontal.sectionVelocity
      (capVelocity P.pinwheelCompletion δ) q| ≤ 4 * p := by
    rw [← eq]
    exact shape.slow hl hs δ (.inl rfl) q.swap
  have np : 0 ≤ 4 * p := (abs_nonneg _).trans (slow 0)
  have atNode (k : ℕ) (mem : leafTime F G (c k) z ∈
      uIcc (leafTime F G (c i) z) (leafTime F G (c j) z)) :
      |leafTime F G (c k) z - l| ≤ u - l + 4 * p * L := by
    have pos : leafX F G (c k) z ∈ Icc 0 L := by
      rw [← pair.along]
      exact (path _ mem).1.1
    have obs : Msh.heights k ∈ Icc l u :=
      ((Msh.nodes.sample (D := fun z => bandWidths P G false p y z) Msh.sample).1 k).1
    have hold : G.position y (c k) = Msh.heights k := G.position_label (Msh.heights k,y)
    have price := CoverGrid.travel G np slow y (leafX F G (c k) z) (c k)
    rw [hold] at price
    apply (abs_sub_le _ (Msh.heights k) _).trans
    rw [add_comm]
    exact add_le_add (by rw [abs_of_nonneg (sub_nonneg.mpr obs.1)]; linarith [obs.2])
      (price.trans (mul_le_mul_of_nonneg_left (abs_le.mpr
        ⟨by linarith [pos.1,hy.2],by linarith [pos.2,hy.1]⟩) np))
  have bound := uIcc_subset_Icc
    (show leafTime F G (c i) z ∈ Icc (l - (u - l + 4 * p * L)) (l + (u - l + 4 * p * L))
      from by rw [mem_Icc]; constructor <;> linarith [(abs_le.mp (atNode i left_mem_uIcc)).1,
        (abs_le.mp (atNode i left_mem_uIcc)).2])
    (show leafTime F G (c j) z ∈ Icc (l - (u - l + 4 * p * L)) (l + (u - l + 4 * p * L))
      from by rw [mem_Icc]; constructor <;> linarith [(abs_le.mp (atNode j right_mem_uIcc)).1,
        (abs_le.mp (atNode j right_mem_uIcc)).2]) (uIoc_subset_uIcc ht)
  exact abs_le.mpr ⟨by linarith [bound.1],by linarith [bound.2]⟩

/-- The smooth contribution is small on all padded windows, including
those that enter the high interval during the block. -/
theorem ordinary_drift {r₀ H ε q' D' u' e' : ℝ} {positive : Bool}
    (ready : Ready P δ x p a S η τ radius err W pad d k')
    (scale : x = rootScale L) (opt : a = optimizer r₀)
    (band : PhaseBand P r₀ H ε β) (hl : 0 ≤ L)
    (clock : ClockBoard P δ p x a r₀ q' D' u' e' positive)
    (small : 4 * p ≤ 1 / x ^ 2) (cover : u - l + 4 * p * L ≤ H * x ^ 24)
    (hy : y ∈ Icc 0 L) (pw : 0 < w)
    {I : Finset ℕ} (sub : I ⊆ Msh.nodes.wholeStarts) :
    let A := fun i => Msh.paddedStarts pad w i (i + g)
    let X := fun i => windowPoints w (A i)
    let low := phaseSource P β (4 * a / x ^ 12)
    (∑ i ∈ I, ∫⁻ z in A i, meanTurn (physicalTurns (f true).flow (f false).flow
      low (Msh.labelsAt i) (Msh.labelsAt (i + g))) (offsetPairs w) z) ≤
      driftPrice (returnVelocity P δ) I A X w (4 * p) (4 * p * (48 * √(2*a) * a / x ^ 18))
        (ENNReal.ofReal (10 * √(2*a) * ε * x ^ 12)) 0 := by
  subst x a
  intro A X low
  let := pair_probability pw
  obtain ⟨eq,shape,_⟩ := band clock small
  have pair : TransversePair (f true).flow (f false).flow := matched_transverse f hl
    ((shape.1.trans_le shape.2.1).trans_le shape.single.1) clock.cut.2 false
  have ma (i) : MeasurableSet (A i) := Msh.padded_measurable pair _ _ _ _
  have mx (i) : MeasurableSet (X i) := windowPoints_measurable (ma i) pw.le
  exact band.low_drift hl clock small pair (Msh.ordinary_separated sub) (offsetPairs w)
    (offset_support pw) (fun i _ => ma i) (fun i _ => mx i)
    (fun _ _ z hz t ht => ⟨z,hz,t,ht,rfl⟩) l (fun i _ z hz t ht =>
      (Msh.padded_band ready hl clock.cut.2 eq shape hy i (i + g) w z hz t ht).trans cover)

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
