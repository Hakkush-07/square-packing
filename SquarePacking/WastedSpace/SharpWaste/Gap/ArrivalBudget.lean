module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ArrivalCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Total width lost at returning and surviving windows -/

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

variable {pad w radius err W β : ℝ} {k' : ℕ}

def missed (pad w : ℝ) (i j : ℕ) :=
  Msh.anchors j w \ (carryX (f true).flow (f false).flow (Msh.labelsAt i) (Msh.labelsAt j) ''
    Msh.endOff pad w i j)

/-- A fixed window is compared to the actual transported image. The
two trimmings use the same three heights, once in each direction. -/
theorem missed_width (ready : Ready P δ x p a S η τ radius err W pad d k')
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (eq : |β| = p)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β) (hy : y ∈ Icc 0 L)
    (nw : 0 ≤ w) (i j : ℕ) :
    let F := (f true).flow
    let G := (f false).flow
    let c := Msh.labelsAt
    let e := edge G (velocity a x) pad (c i) (c j)
    volume (Msh.missed pad w i j) ≤ ENNReal.ofReal (2 * (e 0 + e L + 2 * e y) + 4 * w) +
      ∫⁻ z in Msh.crossingDomain i j, carryDistortion F G (c i) (c j) z := by
  intro F G c e
  have pair : TransversePair F G := matched_transverse f hl
    ((shape.1.trans_le shape.2.1).trans_le shape.single.1) hs false
  let T := carryX F G (c i) (c j)
  let J := (Msh.intervals j).pull F G (c i) (c j) side
  let B := outerStrips L y w e ∪ edgeZone J w
  have ne (u) : 0 ≤ e u := by
    have := ready.size.speed
    have := zero_le_one.trans ready.size.tall
    unfold e CoverGrid.edge height
    positivity
  have part : volume B ≤ ENNReal.ofReal (e 0 + e L + 2 * e y + 4 * w) := by
    apply (measure_union_le ..).trans
    apply (add_le_add (outerStrips_volume L y nw ne) (edgeZone_volume J nw)).trans
    rw [← ENNReal.ofReal_add (by linarith [ne 0,ne L,ne y]) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have trim : volume (Msh.anchors j w \ Msh.trimmed pad w j i) ≤
      ENNReal.ofReal (e 0 + e L + 2 * e y) := by
    have rev (t) : edge G (velocity a x) pad (c j) (c i) t = e t := by
      unfold e CoverGrid.edge height
      rw [abs_sub_comm]
    have tr := Msh.trimmed_width hy pad w j i
    change _ ≤ ENNReal.ofReal (edge G (velocity a x) pad (c j) (c i) 0) + _ + _ at tr
    apply tr.trans
    change ENNReal.ofReal (edge G (velocity a x) pad (c j) (c i) 0) +
      ENNReal.ofReal (edge G (velocity a x) pad (c j) (c i) L) +
      (ENNReal.ofReal (edge G (velocity a x) pad (c j) (c i) y) +
        ENNReal.ofReal (edge G (velocity a x) pad (c j) (c i) y)) ≤ _
    rw [rev,rev,rev,← ENNReal.ofReal_add (ne 0) (ne L),← ENNReal.ofReal_add (ne y) (ne y),
      ← ENNReal.ofReal_add (add_nonneg (ne 0) (ne L)) (add_nonneg (ne y) (ne y)),two_mul]
  have mb : MeasurableSet B :=
    (outerStrips_measurable ..).union (measurableSet_Icc.union measurableSet_Icc)
  have sub : Msh.missed pad w i j ⊆ (Msh.anchors j w \ Msh.trimmed pad w j i) ∪
      T '' (Msh.crossingDomain i j ∩ B) := by
    rintro z ⟨hz,miss⟩
    by_cases ok : z ∈ Msh.trimmed pad w j i
    · exact .inr (Msh.arrival_cover ready hl hs eq shape hy nw i j ⟨ok,miss⟩)
    exact .inl ⟨hz,ok⟩
  apply ((measure_mono sub).trans (measure_union_le ..)).trans
  apply (add_le_add trim ((pair.arrival_width (c i) (c j)
    (Msh.crossingDomain_measurable pair i j) mb).trans (add_le_add part le_rfl))).trans
  rw [← add_assoc,← ENNReal.ofReal_add (by linarith [ne 0,ne L,ne y])
    (by linarith [ne 0,ne L,ne y])]
  exact add_le_add (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl

/-- The whole crossing domain pays for the change of physical width,
independently of which starts are retained. -/
theorem crossing_stretch (ready : Ready P δ x p a S η τ radius err W pad d k')
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (eq : |β| = p)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β)
    (pk : 0 < stride) (pd : 0 < d)
    {j : ℕ → ℕ} {N' : ℕ} (order : Monotone j) (strict : StrictMonoOn j (Iic N'))
    (last : j N' ≤ Msh.nodes.m) (off : Msh.OffReadings (4 * a / x ^ 12)) :
    (∑ i ∈ Finset.range N', ∫⁻ z in Msh.crossingDomain (j i) (j (i + 1)),
      carryDistortion (f true).flow (f false).flow (Msh.labelsAt (j i))
        (Msh.labelsAt (j (i + 1))) z) ≤ ENNReal.ofReal (err * x ^ 24) := by
  let F := (f true).flow
  let G := (f false).flow
  let c := Msh.labelsAt ∘ j
  let I := Finset.range N'
  have ord : Monotone c ∨ Antitone c := Msh.ordered.imp
    (fun h => h.comp order) (fun h => h.comp_monotone order)
  have pair : TransversePair F G := matched_transverse f hl
    ((shape.1.trans_le shape.2.1).trans_le shape.single.1) hs false
  have seq : SeparatedSteps I (Msh.labelsAt ∘ j) (Msh.labelsAt ∘ fun i => j (i + 1)) :=
    separated_chain ord I
  have dist := Msh.stretch_budget eq shape hl hs off seq
    (fun _ hi => (order (Finset.mem_range.mp hi).le).trans last)
    (fun _ hi => (order (Finset.mem_range.mp hi)).trans last)
    (X := fun i => Msh.crossingDomain (j i) (j (i + 1)))
    (fun _ _ => Msh.crossingDomain_measurable pair _ _) (fun _ _ => inter_subset_left)
    (by rintro i _ _ ⟨z,hz,rfl⟩; exact hz.2)
  have cost := ready.transport 0 zero_le_one _ (Msh.selected_count pk pd strict last)
  unfold transportCost at cost
  exact dist.trans ((le_mul_of_one_le_left zero_le (le_trans
    (by norm_num : (1 : ℝ≥0∞) ≤ 8) le_add_self)).trans (le_self_add.trans cost))

/-- The factor involving the number of transitions counts coarse
observations only. Stretch is charged over separated steps. -/
theorem missed_sum (ready : Ready P δ x p a S η τ radius err W pad d k')
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (eq : |β| = p)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β) (hy : y ∈ Icc 0 L)
    (nw : 0 ≤ w) (pk : 0 < stride) (pd : 0 < d)
    {j : ℕ → ℕ} {N' : ℕ} (order : Monotone j) (strict : StrictMonoOn j (Iic N'))
    (last : j N' ≤ Msh.nodes.m) (off : Msh.OffReadings (4 * a / x ^ 12))
    (edges : ∀ q ∈ Icc 0 L, (∑ i ∈ Finset.range N', edge (f false).flow (velocity a x) pad
      (Msh.labelsAt (j i)) (Msh.labelsAt (j (i + 1))) q) ≤ err * x ^ 24) :
    (∑ i ∈ Finset.range N', volume (Msh.missed pad w (j i) (j (i + 1)))) ≤
      ENNReal.ofReal (9 * err * x ^ 24 + 4 * N' * w) := by
  let G := (f false).flow
  let c := Msh.labelsAt ∘ j
  let I := Finset.range N'
  let e := fun q i => edge G (velocity a x) pad (c i) (c (i + 1)) q
  have ne (q i) : 0 ≤ e q i := by
    have na := ready.size.speed
    have np := zero_le_one.trans ready.size.tall
    unfold e CoverGrid.edge height
    positivity
  have fee := Msh.crossing_stretch ready hl hs eq shape pk pd order strict last off
  have p0 := edges 0 (left_mem_Icc.mpr hl)
  have pL := edges L (right_mem_Icc.mpr hl)
  have py := edges y hy
  have pe : 0 ≤ err * x ^ 24 := (Finset.sum_nonneg fun _ _ => ne 0 _).trans p0
  apply (Finset.sum_le_sum (s := I) fun i _ =>
    Msh.missed_width ready hl hs eq shape hy nw (j i) (j (i + 1))).trans
  rw [Finset.sum_add_distrib]
  apply (add_le_add le_rfl fee).trans
  change (∑ i ∈ I, ENNReal.ofReal (2 * (e 0 i + e L i + 2 * e y i) + 4 * w)) + _ ≤ _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by linarith [ne 0 i,ne L i,ne y i]),
    ← ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => by linarith [ne 0 i,ne L i,ne y i]) pe]
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,show I.card = N' from Finset.card_range _]
  change (∑ i ∈ I, e 0 i) ≤ _ at p0
  change (∑ i ∈ I, e L i) ≤ _ at pL
  change (∑ i ∈ I, e y i) ≤ _ at py
  linarith only [p0,pL,py]

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
