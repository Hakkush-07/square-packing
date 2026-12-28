module

public import SquarePacking.WastedSpace.SharpWaste.Gap.EndModel
public import SquarePacking.WastedSpace.SharpWaste.Gap.ReturnCore
public import SquarePacking.WastedSpace.SharpWaste.Gap.CoarseBalance
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Terminal predictions for a family of whole blocks -/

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

variable {β m w pad radius W err width : ℝ} {k' : ℕ} {U : Set ℝ}

/-- The coarse cover is built before choosing windows. Neither the
terminal comparison nor its price needs a low reading at the end. -/
theorem end_transport (ready : Ready P δ x p a S η τ radius err W pad d k')
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (eq : |β| = p)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β)
    (pk : 0 < stride) (pd : 0 < d) (hy : y ∈ Icc 0 L) (board : Icc 0 L ⊆ Icc s r)
    (test : ∀ z, ok z → FlightTest (f true).flow (f false).flow r y (radius * x ^ 12)
      (1 / x ^ 2) (x ^ 11) width U z)
    (step : |stride * v| = x ^ 12 / (d * a)) (band : u - l ≤ (S + 1) * x ^ 24)
    (off : Msh.OffReadings (4 * a / x ^ 12)) (pw : 0 < w)
    {I : Finset ℕ} (sub : I ⊆ Msh.nodes.wholeStarts)
    {V : ℕ → Set ℝ} (mv : ∀ i ∈ I, MeasurableSet (V i))
    (keep : ∀ i ∈ I, V i ⊆ Msh.trimmed pad w i (i + g))
    (finish : ∀ i ∈ I, carryX (f true).flow (f false).flow (Msh.labelsAt i)
      (Msh.labelsAt (i + g)) '' V i ⊆ Msh.returnCore m w (i + g) i)
    {Q : ℕ → ℝ → ℝ} (mq : ∀ i ∈ I, Measurable (Q i)) :
    let F := (f true).flow
    let G := (f false).flow
    let c := Msh.labelsAt
    let σ := 4 * a / x ^ 12
    let low := fun i => physicalTurns F G (phaseSource P β σ) (c i) (c (i + g))
    let raw := fun i => physicalTurns F G (binarySource P β σ) (c i) (c (i + g))
    let phase := fun i z => Msh.character β i z * gridPhase (Q i z)
    (∑ i ∈ I, ∫⁻ z in V i, ENNReal.ofReal (pairMean (phase i) (offsetPairs w) z)) ≤
      (∑ i ∈ I, ∫⁻ z in Msh.returnCore m w (i + g) i,
        ENNReal.ofReal (pairMean (Msh.character β (i + g)) (offsetPairs w) z)) +
      2 * ENNReal.ofReal (err * x ^ 24) +
      ENNReal.ofReal (2 * π) * ((∑ i ∈ I, ∫⁻ z in V i, meanTurn (low i) (offsetPairs w) z) +
        2 * ∑ i ∈ I, ∫⁻ z in windowPoints w (V i),
          ENNReal.ofReal |raw i z - (Q i z + low i z)|) := by
  intro F G c σ low raw phase
  let C := Msh.nodes
  let j := C.coarse.node
  let J := Finset.range C.coarse.m
  let X := fun k => Interior G L (velocity a x) pad (c (j k)) (c (j (k + 1)))
  have index (i) (hi : i ∈ I) : ∃ k ∈ J, j k = i ∧ j (k + 1) = i + g := by
    have mem : i ∈ J.image j := by
      rw [show J.image j = _ from C.coarse_starts]
      exact Finset.mem_union_left _ (sub hi)
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp mem
    refine ⟨k,hk,rfl,?_⟩
    rcases C.coarse_step hk with block|gap
    · exact block.2
    exact ((Finset.mem_sdiff.mp gap.1).2 (Finset.mem_filter.mp (sub hi)).1).elim
  choose! idx member start stop using index
  have inj : InjOn idx ↑I := fun i hi k hk h =>
    (start i hi).symm.trans ((congrArg j h).trans (start k hk))
  have part : I.image idx ⊆ J := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    exact member k hk
  have pair : TransversePair F G := matched_transverse f hl
    ((shape.1.trans_le shape.2.1).trans_le shape.single.1) hs false
  have cover := (Msh.grid_paths ready hl hs eq shape pk pd hy board test step band
    C.coarse.mono C.coarse.strict C.coarse_last.le).1
  obtain ⟨D,est,cost⟩ := (Classical.choose_spec covered_phase).2 hl hs shape pair cover
  have ends := cover.ends pair hl hs shape
  have ord : Monotone (c ∘ j) ∨ Antitone (c ∘ j) := Msh.ordered.imp
    (fun h => h.comp C.coarse.mono) (fun h => h.comp_monotone C.coarse.mono)
  have seq : SeparatedSteps J (Msh.labelsAt ∘ j) (Msh.labelsAt ∘ fun k => j (k + 1)) :=
    separated_chain ord J
  have stretch := Msh.stretch_budget eq shape hl hs off seq
    (fun _ hk => (C.coarse.mono (Finset.mem_range.mp hk).le).trans_eq C.coarse_last)
    (fun _ hk => (C.coarse.mono (Finset.mem_range.mp hk)).trans_eq C.coarse_last)
    (X := X) (fun _ _ => measurableSet_Icc)
    (fun _ hk => (ends _ hk).1) (fun _ hk => (ends _ hk).2)
  let fee := fun k => 10 * (∫⁻ z in X k, carryDistortion F G (c (j k)) (c (j (k + 1))) z) +
    2 * ∫⁻ z in X k, D k z
  have pay : (∑ i ∈ I, fee (idx i)) ≤ 2 * ENNReal.ofReal (err * x ^ 24) := by
    rw [← Finset.sum_image inj]
    apply (Finset.sum_le_sum_of_subset part).trans
    unfold fee
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    apply (add_le_add (mul_le_mul_right stretch _) (mul_le_mul_right cost _)).trans
    have price := ready.transport 0 zero_le_one _
      (Msh.selected_count pk pd C.coarse.strict C.coarse_last.le)
    apply le_trans _ (mul_le_mul_right price 2)
    unfold transportCost
    rw [ENNReal.ofReal_zero,zero_add,mul_add 2 (8 * _),← mul_assoc 2 8,← mul_assoc 2 2]
    exact add_le_add (mul_le_mul_left (by norm_num : 10 ≤ (2 : ℝ≥0∞) * 8) _)
      (mul_le_mul_left (by norm_num : 2 ≤ (2 : ℝ≥0∞) * 2) _)
  apply le_trans _ (add_le_add (add_le_add le_rfl pay) le_rfl)
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have inside : windowPoints w (V i) ⊆ X (idx i) := by
    unfold X
    rw [start i hi,stop i hi]
    rintro _ ⟨z,hz,t,ht,rfl⟩
    obtain ⟨lo,up⟩ := (keep i hi hz).1.2
    exact ⟨lo.le.trans (le_add_of_nonneg_right ht.1),
      (add_le_add le_rfl ht.2).trans (le_sub_iff_add_le.mp up.le)⟩
  have bound : PhysicalResidual F G σ β (c i) (c (i + g)) (X (idx i)) (D (idx i)) := by
    have aux : PhysicalResidual F G σ β (c (j (idx i))) (c (j (idx i + 1)))
        (X (idx i)) (D (idx i)) := (est _ (member i hi)).2
    rwa [start i hi,stop i hi] at aux
  unfold fee
  rw [start i hi,stop i hi]
  exact end_model pair hl hs shape (c i) (c (i + g)) pw (mq i hi) (mv i hi)
    (windowPoints_measurable (mv i hi) pw.le) (fun z hz t ht => ⟨z,hz,t,ht,rfl⟩)
    inside (finish i hi) (est _ (member i hi)).1 bound

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
