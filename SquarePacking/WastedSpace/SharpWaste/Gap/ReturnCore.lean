module

public import SquarePacking.WastedSpace.SharpWaste.Gap.GapWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Initial phase readings needed for a return -/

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

/-- The middle of the initial interval, restricted to points absent at
the last observation. The left end of the averaging window is z. -/
def returnCore (m w : ℝ) (i j : ℕ) :=
  {z | Icc (z - m) (z + w + m) ⊆ (Msh.intervals i).run side} \
    (Msh.intervals j).pull (f true).flow (f false).flow (Msh.labelsAt i) (Msh.labelsAt j) side

def traceValue (β clip m w : ℝ) (i j : ℕ) :=
  clippedValue (Msh.character β i) clip w (Msh.returnCore m w i j)

/-- All points in a transported window stay on the chosen open side, so
the observed high intersection at its start must be on this side too. -/
theorem returning_hit (ready : Ready P δ x p a S η τ radius err W pad d k')
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (eq : |β| = p)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β) (hy : y ∈ Icc 0 L)
    {i j : ℕ} {z : ℝ} (mem : z ∈ Msh.returning pad w i j) :
    z ∈ reaches w ((Msh.intervals i).run side) := by
  let F := (f true).flow
  let G := (f false).flow
  have pair : TransversePair F G := matched_transverse f hl
    ((shape.1.trans_le shape.2.1).trans_le shape.single.1) hs false
  have any := (Msh.returning_iff.mp mem).2
  have inside (u) (lo : z ≤ u) (hi : u ≤ z + w) : u ∈ insideSpan L y side := by
    have win : u ∈ windowPoints w (Msh.endOff pad w i j) :=
      ⟨z,mem.1,u-z,⟨by linarith,by linarith⟩,by ring⟩
    have path := (Msh.endOff_path ready hl hs eq shape hy i j w
      (crossingLabel G F (Msh.labelsAt i) u) (by rwa [pair.leaf_inverse]) _ left_mem_uIcc).2
    rwa [pair.along,pair.leaf_inverse] at path
  cases side
  · apply any.resolve_right
    rintro ⟨u,hit,lo,hi⟩
    exact (show u ∈ Ioo 0 y from inside u lo hi).2.not_ge ((Msh.intervals i).above hit).1
  apply any.resolve_left
  rintro ⟨u,hit,lo,hi⟩
  exact (show u ∈ Ioo y L from inside u lo hi).1.not_ge ((Msh.intervals i).below hit).2

/-- All mixed windows, and the additional margins needed by a backward
test, cost only the two ends of the high interval. -/
theorem return_margin (ready : Ready P δ x p a S η τ radius err W pad d k')
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (eq : |β| = p)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β) (hy : y ∈ Icc 0 L)
    (nw : 0 ≤ w) {clip m : ℝ} (nc : 0 ≤ clip) (nm : 0 ≤ m) (i j : ℕ) :
    Msh.returnValue β clip pad w i j ≤ Msh.traceValue β clip m w i j +
      ENNReal.ofReal clip * ENNReal.ofReal (2 * (w + 2 * m)) := by
  let I := (Msh.intervals i).run side
  let B := (fun z : ℝ => z - m) ⁻¹' edgeZone I (w + 2 * m)
  have vol : volume B ≤ ENNReal.ofReal (2 * (w + 2 * m)) := by
    unfold B
    rw [show (fun z : ℝ => z - m) = (· + -m) by ext; ring,measure_preimage_add_right]
    exact edgeZone_volume I (by positivity)
  have board : I ⊆ Icc 0 L := by
    unfold I
    cases side
    · exact (Msh.intervals i).below.trans (Icc_subset_Icc le_rfl hy.2)
    exact (Msh.intervals i).above.trans (Icc_subset_Icc hy.1 le_rfl)
  have sub : Msh.returning pad w i j ⊆ Msh.returnCore m w i j ∪ B := by
    intro z hz
    obtain ⟨u,hit,lo,hi⟩ := Msh.returning_hit ready hl hs eq shape hy hz
    by_cases core : Icc (z-m) (z+w+m) ⊆ I
    · exact .inl ⟨core,fun h => hz.1.2 ⟨z,h,le_rfl,le_add_of_nonneg_right nw⟩⟩
    obtain ⟨v,⟨vl,vh⟩,miss⟩ := not_subset.mp core
    exact .inr (edge_hit ((Msh.intervals i).interval side) (bddBelow_Icc.mono board)
      (bddAbove_Icc.mono board)
      (show u - (z-m) ∈ Icc (0 : ℝ) (w + 2*m) from ⟨by linarith,by linarith⟩)
      (show v - (z-m) ∈ Icc (0 : ℝ) (w + 2*m) from ⟨by linarith,by linarith⟩)
      (by rwa [add_sub_cancel] : z-m + (u-(z-m)) ∈ I)
      (by rwa [add_sub_cancel] : z-m + (v-(z-m)) ∉ I))
  unfold returnValue traceValue clippedValue
  apply ((lintegral_mono_set sub).trans (lintegral_union_le ..)).trans
  apply add_le_add le_rfl
  apply le_trans _ (mul_le_mul_right vol _)
  rw [← setLIntegral_const]
  exact lintegral_mono fun z => ENNReal.ofReal_le_ofReal (clippedMean_bounds _ _ nc z).2

theorem core_sub {m : ℝ} (nm : 0 ≤ m) (nw : 0 ≤ w) (i j : ℕ) :
    Msh.returnCore m w i j ⊆ (Msh.intervals i).run side \
      (Msh.intervals j).pull (f true).flow (f false).flow (Msh.labelsAt i) (Msh.labelsAt j) side :=
  fun z hz => ⟨hz.1 (show z ∈ Icc (z - m) (z + w + m) from ⟨by linarith,by linarith⟩),hz.2⟩

theorem exit_width (pair : TransversePair (f true).flow (f false).flow) (i : ℕ) :
    volume ((Msh.intervals i).run side \ Msh.blockRun i g) ≤ Msh.withdrawals i := by
  apply le_trans _ (excess_union (Msh.blockRun i) volume g)
  apply measure_mono
  rintro z ⟨inside,clear⟩
  refine ⟨mem_iUnion₂.mpr ⟨0,Nat.zero_le _,?_⟩,clear⟩
  change carryX (f true).flow (f false).flow (Msh.labelsAt i) (Msh.labelsAt i) z ∈
    (Msh.intervals i).run side
  simpa only [carryX,Function.comp_apply,pair.leaf_inverse] using inside

theorem trace_withdrawal (pair : TransversePair (f true).flow (f false).flow)
    (β : ℝ) {clip : ℝ} (nc : 0 ≤ clip) (nw : 0 ≤ w) (i : ℕ) :
    Msh.traceValue β clip 0 w i (i+g) ≤ ENNReal.ofReal clip * Msh.withdrawals i := by
  have price := (measure_mono (Msh.core_sub le_rfl nw i (i+g))).trans (Msh.exit_width pair i)
  apply le_trans _ (mul_le_mul_right price _)
  rw [← setLIntegral_const]
  exact lintegral_mono fun z => ENNReal.ofReal_le_ofReal (clippedMean_bounds _ _ nc z).2

/-- Only reset blocks and missing strips need the high trace. Growth
blocks pay from their total withdrawals. -/
theorem return_split (ready : Ready P δ x p a S η τ radius err W pad d k')
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (eq : |β| = p)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β) (hy : y ∈ Icc 0 L)
    (nw : 0 ≤ w) {clip m : ℝ} (nc : 0 ≤ clip) (nm : 0 ≤ m) :
    let I := Msh.nodes.wholeStarts
    let J := I ∩ Msh.growth
    let K := I \ Msh.growth
    let R := Msh.returnValue β clip pad w
    let T := Msh.traceValue β clip m w
    (∑ i ∈ I, R i (i+g)) + (∑ i ∈ Msh.gaps, R i (i+1)) ≤
      ((∑ i ∈ K, T i (i+g)) + ∑ i ∈ Msh.gaps, T i (i+1)) +
      ENNReal.ofReal clip * ((∑ i ∈ J, Msh.withdrawals i) +
        J.card * ENNReal.ofReal (2 * w) +
        ((K.card : ℝ≥0∞) + Msh.gaps.card) * ENNReal.ofReal (2 * (w + 2 * m))) := by
  intro I J K R T
  have pair := matched_transverse f hl
    ((shape.1.trans_le shape.2.1).trans_le shape.single.1) hs false
  have pay {m : ℝ} := Msh.return_margin ready hl hs eq shape hy nw (m := m) nc
  have grow (i) : R i (i+g) ≤ ENNReal.ofReal clip * Msh.withdrawals i +
      ENNReal.ofReal clip * ENNReal.ofReal (2 * w) := by
    have step := pay (m := 0) le_rfl i (i+g)
    rw [mul_zero,add_zero] at step
    exact step.trans (add_le_add (Msh.trace_withdrawal pair β nc nw i) le_rfl)
  rw [← Finset.sum_inter_add_sum_sdiff I Msh.growth]
  apply (add_le_add (add_le_add (Finset.sum_le_sum fun i _ => grow i)
    (Finset.sum_le_sum fun i _ => pay nm i (i+g)))
    (Finset.sum_le_sum fun i _ => pay nm i (i+1))).trans
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  unfold T J K
  exact le_of_eq (by ring)

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
