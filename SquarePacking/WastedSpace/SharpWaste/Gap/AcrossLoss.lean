module

public import SquarePacking.WastedSpace.SharpWaste.Gap.AcrossStarts
public import SquarePacking.WastedSpace.SharpWaste.Gap.ArrivalBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Width of the starts missed after transporting across gaps -/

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

variable {β m w pad radius W err : ℝ} {k' : ℕ}

def acrossMissed (pad m w : ℝ) (i : ℕ) :=
  Msh.returnCore m w (i + 1) (i + 1 + g) \ carryX (f true).flow (f false).flow
    (Msh.labelsAt i) (Msh.labelsAt (i + 1)) '' Msh.across pad m w i

theorem across_missed (ready : Ready P δ x p a S η τ radius err W pad d k')
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (eq : |β| = p)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β) (hy : y ∈ Icc 0 L)
    (nm : 0 ≤ m) (nw : 0 ≤ w) (pk : 0 < stride) (pd : 0 < d)
    (off : Msh.OffReadings (4 * a / x ^ 12))
    (edges : ∀ q ∈ Icc 0 L, (∑ i ∈ Finset.range Msh.nodes.m,
      edge (f false).flow (velocity a x) pad (Msh.labelsAt i) (Msh.labelsAt (i + 1)) q) ≤
        err * x ^ 24) :
    (∑ i ∈ Msh.gaps, volume (Msh.acrossMissed pad m w i)) ≤
      (∑ i ∈ Msh.gaps, volume (Msh.newHigh i)) +
        ENNReal.ofReal (5 * err * x ^ 24 + Msh.gaps.card * (8 * w + 4 * m)) := by
  let F := (f true).flow
  let G := (f false).flow
  let c := Msh.labelsAt
  let e := fun q i => edge G (velocity a x) pad (c i) (c (i + 1)) q
  have pair : TransversePair F G := matched_transverse f hl
    ((shape.1.trans_le shape.2.1).trans_le shape.single.1) hs false
  have np := zero_le_one.trans ready.size.tall
  have na := ready.size.speed
  have ne (q i) : 0 ≤ e q i := by unfold e CoverGrid.edge height; positivity
  have step (i) : volume (Msh.acrossMissed pad m w i) ≤ volume (Msh.newHigh i) +
      (ENNReal.ofReal (e 0 i + e L i + 2 * e y i + 8 * w + 4 * m) +
        ∫⁻ z in Msh.crossingDomain i (i + 1), carryDistortion F G (c i) (c (i + 1)) z) := by
    apply ((measure_mono (Msh.across_cover pair hy nm nw pad i)).trans (measure_union_le ..)).trans
    exact add_le_add le_rfl ((pair.arrival_width _ _ (Msh.crossingDomain_measurable pair _ _)
      (Msh.gapEdges_measurable ..)).trans
      (add_le_add (Msh.gapEdges_volume nm nw na np i) le_rfl))
  have sub : Msh.gaps ⊆ Finset.range Msh.nodes.m := Finset.sdiff_subset
  have fee := Msh.crossing_stretch ready hl hs eq shape pk pd (j := id) monotone_id
    (strictMono_id.strictMonoOn _) (le_refl Msh.nodes.m) off
  have edgeSum (q) (hq : q ∈ Icc 0 L) : (∑ i ∈ Msh.gaps, e q i) ≤ err * x ^ 24 :=
    (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => ne q i)).trans (edges q hq)
  have p0 := edgeSum 0 (left_mem_Icc.mpr hl)
  have pL := edgeSum L (right_mem_Icc.mpr hl)
  have py := edgeSum y hy
  have pe : 0 ≤ err * x ^ 24 := (Finset.sum_nonneg fun _ _ => ne 0 _).trans p0
  apply (Finset.sum_le_sum fun i _ => step i).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  apply add_le_add le_rfl
  apply (add_le_add le_rfl ((Finset.sum_le_sum_of_subset sub).trans fee)).trans
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by linarith [ne 0 i,ne L i,ne y i]),
    ← ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => by linarith [ne 0 i,ne L i,ne y i]) pe]
  apply ENNReal.ofReal_le_ofReal
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  linarith only [p0,pL,py]

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
