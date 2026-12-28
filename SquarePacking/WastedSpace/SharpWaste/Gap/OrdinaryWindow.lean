module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Survivors
public import SquarePacking.WastedSpace.SharpWaste.Gap.BlockTurns
public import SquarePacking.WastedSpace.SharpWaste.Gap.BlockWithdrawals
import Mathlib.Tactic.Linarith

/-! # Clocks and physical windows on one sampled block -/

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

open scoped Interval

/-- The spacing tolerance from FlightTest, before conversion to turns. -/
def tickError (x Δ : ℝ) := 2 * x ^ 11 + 2 * (1 / x ^ 2) ^ 2 * (|Δ| + 2 * x ^ 11)

namespace BandMesh

variable {pad w radius err W β width : ℝ} {i k' : ℕ} {U : Set ℝ}

/-- The very same history charge used in blockHistory, grouped by first leaf. -/
def ordinaryHistory (i : ℕ) :=
  let F := (f true).flow
  let G := (f false).flow
  ∑ j ∈ Finset.range g, ∫⁻ z, originHistory P .vertical p F G (Msh.intervals (i + j))
    side (Msh.firstLabel (i + j)) (Msh.labelsAt (i + j)) (Msh.labelsAt (i + j + 1)) z

theorem ordinary_history_sum {I : Finset ℕ} (sub : I ⊆ Msh.nodes.wholeStarts) :
    ∑ i ∈ I, Msh.ordinaryHistory i ≤ Msh.blockHistory :=
  Msh.nodes.whole_sum sub (fun j => ∫⁻ z, originHistory P .vertical p (f true).flow
    (f false).flow (Msh.intervals j) side (Msh.firstLabel j) (Msh.labelsAt j)
      (Msh.labelsAt (j + 1)) z)

/-- Use the same windows for both physical sources, including returns. -/
def ordinaryVariation (pad w : ℝ) (i : ℕ) (q' : Point → ℝ) :=
  ∫⁻ z in Msh.endOff pad w i (i + g), meanTurn (physicalTurns (f true).flow
    (f false).flow q' (Msh.labelsAt i) (Msh.labelsAt (i + g))) (offsetPairs w) z

/-- Both contributions use the initial coordinates. No return is counted
twice, even when a window straddles an endpoint of the initial interval. -/
theorem ordinary_split (pair : TransversePair (f true).flow (f false).flow)
    (nw : 0 ≤ w) (pad : ℝ) (i : ℕ) (q' : Point → ℝ) :
    let cost := meanTurn (physicalTurns (f true).flow (f false).flow q'
      (Msh.labelsAt i) (Msh.labelsAt (i + g))) (offsetPairs w)
    Msh.ordinaryVariation pad w i q' =
      (∫⁻ z in Msh.survivors pad w i (i + g), cost z) +
      ∫⁻ z in Msh.returning pad w i (i + g), cost z := by
  intro cost
  rw [returning,add_comm,← lintegral_union (Msh.survivors_measurable pair nw pad i (i + g))
    disjoint_sdiff_left,sdiff_union_self,union_eq_self_of_subset_right Msh.survivors_endOff]
  rfl

/-- The tick comparison uses just the padding. A window can end on
either side of the high interval, or inside it. -/
theorem padded_clock (ready : Ready P δ x p a S η τ radius err W pad d k')
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (eq : |β| = p)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β)
    (hy : y ∈ Icc 0 L) (board : Icc 0 L ⊆ Icc s r)
    (test : ∀ z, ok z → FlightTest (f true).flow (f false).flow r y (radius * x ^ 12)
      (1 / x ^ 2) (x ^ 11) width U z)
    (step : |stride * v| = x ^ 12 / (d * a))
    (hi : i ∈ Msh.nodes.wholeStarts) (m : ℝ)
    {V : Set ℝ} (keep : V ⊆ Msh.paddedStarts pad w i (i + g)) :
    let F := (f true).flow
    let G := (f false).flow
    let c := fun j => Msh.labelsAt (i + j)
    let X := windowPoints w V
    let κ := 1 - cos β
    let Δ := stride * v
    (∀ z, leafX F G (c 0) z ∈ X → ∀ j < g,
      ∀ t ∈ uIcc (leafTime F G (c j) z) (leafTime F G (c (j + 1)) z),
        F.sectionPath z t ∈ rect L L ∧ F.position t z ∈ insideSpan L y side) ∧
    ∀ z ∈ X, (∑ j ∈ Finset.range g, |stepTurns F G β (c 0) (c j) (c (j + 1)) z - κ * m|) ≤
      κ * (g * (tickError x Δ + |Δ - m|)) := by
  intro F G c X κ Δ
  have nk : 0 ≤ κ := sub_nonneg.mpr (cos_le_one _)
  have hp := (shape.1.trans_le shape.2.1).trans_le shape.single.1
  have pair : TransversePair F G := matched_transverse f hl hp hs false
  have path (z) (hz : leafX F G (c 0) z ∈ X) (j : ℕ) (hj : j < g)
      (t) (ht : t ∈ uIcc (leafTime F G (c j) z) (leafTime F G (c (j + 1)) z)) :
      F.sectionPath z t ∈ rect L L ∧ F.position t z ∈ insideSpan L y side := by
    obtain ⟨z₀,hz₀,dt,delta,hit⟩ := hz
    have flight := Msh.padded_path hy hl hs shape ready.size.speed ready.small
      (by rw [eq]; exact ready.tilt) (zero_le_one.trans ready.size.tall) (keep hz₀) delta
    dsimp only at flight
    have id : crossingLabel (f false).flow (f true).flow (Msh.labelsAt i) (z₀ + dt) = z := by
      rw [hit]
      exact pair.leaf_label _ _
    rw [id] at flight
    apply flight t
    have between (k) (hk : k ≤ g) :
        leafTime F G (c k) z ∈ uIcc (leafTime F G (c 0) z) (leafTime F G (c g) z) := by
      have mono := (pair.ordered_time z).monotone
      have left := Nat.le_add_right i k
      have right := Nat.add_le_add_left hk i
      rcases Msh.ordered with up | down
      · exact mem_uIcc.mpr (.inl ⟨mono (up left),mono (up right)⟩)
      exact mem_uIcc.mpr (.inr ⟨mono (down right),mono (down left)⟩)
    exact (ordConnected_uIcc.uIcc_subset (between j hj.le) (between (j+1) hj)) ht
  have close (z) (hz : z ∈ X) : (∑ j ∈ Finset.range g,
      |stepTurns F G β (c 0) (c j) (c (j + 1)) z - κ * m|) ≤
      κ * (g * (tickError x Δ + |Δ - m|)) := by
    let u := crossingLabel G F (c 0) z
    have bound (j) (hj : j < g) :
        |stepTurns F G β (c 0) (c j) (c (j + 1)) z - κ * m| ≤
          κ * (tickError x Δ + |Δ - m|) := by
      have timed := ((Msh.nodes.whole_block hi).2 j hj).1
      have diff : Msh.heights (i + j + 1) - Msh.heights (i + j) = Δ := by
        rw [heights,Msh.nodes.timed timed,add_sub_cancel_left]
      have hit : leafX F G (c j) u ∈ Icc 0 L := by
        have pos := (path u (by unfold u; rwa [pair.leaf_inverse]) j hj _ left_mem_uIcc).1.1
        change F.position _ u ∈ Icc 0 L at pos
        rwa [pair.along] at pos
      have len := ((test _ (Msh.retained (i + j)).1).2 (Msh.heights (i + j + 1))
        (by rw [diff]; exact step.trans_le ready.size.near) u (board hit)).2
      rw [diff] at len
      let dt := leafTime F G (c (j + 1)) u - leafTime F G (c j) u
      change |κ * dt - κ * m| ≤ _
      rw [← mul_sub,abs_mul,abs_of_nonneg nk]
      exact mul_le_mul_of_nonneg_left ((abs_sub_le dt Δ m).trans (add_le_add_left len _)) nk
    apply (Finset.sum_le_sum (fun j hj => bound j (Finset.mem_range.mp hj))).trans
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_left_comm]
  exact ⟨path,close⟩

theorem history_charge (eq : |β| = p) (hi : i ∈ Msh.nodes.wholeStarts) :
    let F := (f true).flow
    let G := (f false).flow
    let c := fun j => Msh.labelsAt (i + j)
    (∑ j ∈ Finset.range g, ∫⁻ z, originHistory P .vertical |β| F G
      (Msh.intervals (i + j)) side (c 0) (c j) (c (j + 1)) z) = Msh.ordinaryHistory i := by
  intro F G c
  unfold ordinaryHistory
  rw [eq]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Msh.block_start hi (Finset.mem_range.mp hj),Nat.add_assoc i j 1]
  rfl

theorem ordinary_window (ready : Ready P δ x p a S η τ radius err W pad d k')
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (eq : |β| = p)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β)
    (hy : y ∈ Icc 0 L) (board : Icc 0 L ⊆ Icc s r)
    (test : ∀ z, ok z → FlightTest (f true).flow (f false).flow r y (radius * x ^ 12)
      (1 / x ^ 2) (x ^ 11) width U z)
    (step : |stride * v| = x ^ 12 / (d * a)) (pw : 0 < w)
    (hi : i ∈ Msh.nodes.wholeStarts) (m : ℝ) :
    let σ := 4 * a / x ^ 12
    let Δ := stride * v
    let factor := ENNReal.ofReal (1 - cos p)
    Msh.ordinaryVariation pad w i (binarySource P β σ) ≤
      2 * (factor * Msh.ordinaryHistory i +
        ENNReal.ofReal (g * (tickError x Δ + |Δ - m|)) * (factor * Msh.withdrawals i)) +
      factor * ENNReal.ofReal (g * |m| * (2 * w)) +
      Msh.ordinaryVariation pad w i (phaseSource P β σ) := by
  intro σ Δ factor
  let F := (f true).flow
  let G := (f false).flow
  let c := fun j => Msh.labelsAt (i + j)
  let T := Msh.endOff pad w i (i + g)
  let X := windowPoints w T
  let κ := 1 - cos β
  have nk : 0 ≤ κ := sub_nonneg.mpr (cos_le_one _)
  have scale : κ = 1 - cos p := by rw [← eq,cos_abs]
  have hp := (shape.1.trans_le shape.2.1).trans_le shape.single.1
  have pair : TransversePair F G := matched_transverse f hl hp hs false
  have cap : σ ≤ π / 8 := by
    unfold slopeCutoffAngle at hs
    exact (shape.2.1.trans (shape.single.1.trans hs)).trans (by linarith [pi_pos])
  have ma : MeasurableSet T := Msh.endOff_measurable pair pw.le pad i (i + g)
  have mx : MeasurableSet X := windowPoints_measurable ma pw.le
  obtain ⟨path,close⟩ := Msh.padded_clock ready hl hs eq shape hy board test step hi m
    (V := T) sdiff_subset
  have h := block_window pair P β hl hy shape.1 cap c (fun j => Msh.intervals (i + j)) side
    pw ma mx (fun x hx t ht => ⟨x,hx,t,ht,rfl⟩) (Msh.endOff_disjoint pad w i (i + g))
    path (fun _ => κ * m) close
  dsimp only at h
  rw [Msh.history_charge eq hi,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    abs_mul,abs_of_nonneg nk,
    show g * (κ * |m|) * (2 * w) = κ * (g * |m| * (2 * w)) by ring,
    ENNReal.ofReal_mul nk,ENNReal.ofReal_mul nk,
    mul_assoc (ENNReal.ofReal κ) (ENNReal.ofReal (g * (tickError x Δ + |Δ - m|))),
    mul_left_comm (ENNReal.ofReal κ) (ENNReal.ofReal (g * (tickError x Δ + |Δ - m|))),
    scale,show 1 - cos β = 1 - cos p from scale] at h
  exact h

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
