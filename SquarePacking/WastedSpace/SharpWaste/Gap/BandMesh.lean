module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ClockCoverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A measured mesh on one band, with all tests at the same displacement -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool} {p q S σ η y B H τ : ℝ} {T : Set ℝ}

/-- Retain the original indices, every geometric witness and the exact
reset groups for the history and phase tests. -/
structure BandMesh (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j side : Bool) (p q y l u B H τ t short S η E : ℝ)
    (g stride m : ℕ) (v e rate b allowance : ℝ) (ok : ℝ → Prop) where
  base : ℝ
  blocks : ℕ
  missing : Finset ℕ
  brief : Finset ℕ
  labels : Set ℝ
  fixed : FixedLabels (f j).flow (f (!j)).flow L H labels
  sub : missing ⊆ Finset.range blocks
  starts : brief ⊆ Finset.range blocks
  short_bound : g * |stride * v| * brief.card ≤ 2 * (t * (u - l) + short * x ^ 24)
  missing_bound : g * |stride * v| * missing.card ≤
    4 * sampleLoss g stride e x H allowance + g * |stride * v|
  paired : ∀ i < blocks, i ∉ missing →
    (0 < i ∧ i - 1 ∉ missing) ∨ (i + 1 < blocks ∧ i + 1 ∉ missing)
  sample : BlockSample (Finset.range blocks) g stride m l u v e t
    (fun z => bandWidths P (f j).flow j p y z side)
    (fun z => (ok z ∧ ObservedRun f R j p q y B H τ labels z) ∧
      BackwardTest l u v e stride m (fun z => bandWidths P (f j).flow j p y z (!side)) z)
    base missing brief
  nodes : NodeChain (stepNodes blocks g missing)
  intervals : ℕ → Snapshot L y τ
  matched : ∀ i ≤ nodes.m, MatchesRun f R j p q y τ
    (nodes.heights base (stride * v) i) (intervals i)
  count : nodes.m * (stride / (m : ℝ)) ≤ 2 * (rate * (S * x ^ 24))
  measured :
    let z := nodes.heights base (stride * v)
    let F := (f (!j)).flow
    let G := (f j).flow
    MeasuredChain F G y τ L (fun i => G.label (z i, y))
      (fun i => bandWidths P G j p y (z i)) nodes.m (nodes.steps (stepStarts blocks g missing))
      side p S x η H E (stride / (m : ℝ)) (stride * e) intervals
  mesh : Mesh b (rate * (S * x ^ 24)) (stride / (m : ℝ))
  actual :
    let z := nodes.heights base (stride * v)
    let F := (f (!j)).flow
    let G := (f j).flow
    let c := fun i => G.label (z i, y)
    nodes.realizes mesh (fun i => (1 - cos p) * gained F G intervals c i side)
      (fun i => (1 - cos p) * withdrawn F G intervals c i side)

/-- Simultaneous finite selection. The signs, gaps, endpoint widths,
interval observations, clock and variation budget refer to one mesh. -/
theorem RunBand.mesh {l u a r' B' w e t short E extra b tol : ℝ} {positive : Bool}
    {m g stride : ℕ}
    (band : RunBand f R j p q y l u B H τ)
    (budget : RunBudget f R p q S σ η)
    (sec : ClockSection P δ p x a r' σ B' w e positive (axis j) y l u)
    (test : ShortSpans P δ p x y l u t short (axis j))
    (hl : 0 ≤ L) (hp : 0 < δ) (cap : δ ≤ slopeCutoffAngle)
    (sep : 2 * (q * (1 / x ^ 6)) < p) (ns : 0 ≤ S) (ne : 0 ≤ η)
    (nt : 0 ≤ τ) (pp : 0 < p) (pb : 0 < B)
    {t' : ℝ} (single : SingleHigh P.pinwheelCompletion δ t' p)
    (nE : 0 ≤ E) (flux : (∫⁻ z,
      lineFlux ((axis (!j)).sectionVelocity (capVelocity P.pinwheelCompletion δ)) z) ≤
        ENNReal.ofReal E)
    (side : Bool) (pg : 0 < g) (pk : 0 < stride) (pw : 0 < w)
    (eq : w * (a / x ^ 12) = 1 / m) (pe : 0 ≤ e) (ph : 0 < H)
    (pt : 0 < t * (u - l) + short * x ^ 24) (pr : 0 < a / x ^ 12)
    {ok : ℝ → Prop} (more : OffLines extra ok) (nn : 0 ≤ extra)
    (size : g * (stride / (m : ℝ)) ≤ b)
    (cover : CoverageScale (S * x ^ 24) l u (g * (stride * w))
      (sampleLoss g stride e x H extra) tol)
    (scale : VariationScale p S x η H τ E (stride / (m : ℝ)) (stride * e) b
      (a / x ^ 12 * (S * x ^ 24)) tol) :
    Nonempty (BandMesh f R j side p q y l u B H τ t short S η E g stride m
      (clockShift (axis j) side positive w) e (a / x ^ 12) b extra ok) := by
  obtain ⟨U,z,n',X,Y,fix',lo,hi,sub,idx,left,lost,brief,pair,test'⟩ :=
    band.paired sec test budget.1 side pg pk pw eq pe ph pt more nn cover.room
  let C := NodeChain.sort _ (nodes_nonempty sub left pg)
  let v := clockShift (axis j) side positive w
  let W := bandWidths P (f j).flow j p y
  obtain ⟨data,both⟩ := C.sample (D := W) test'
  have hy : y ∈ Icc 0 L := ⟨by linarith [sec.1.1],by linarith [sec.1.2]⟩
  obtain ⟨V,agree,chain⟩ := budget.measured_chain hl hp cap sep ns ne nt pp hy pb single
    nE flux (C.ordered z (stride * v)) (fun i _ => (data i).2.2) (Finset.filter_subset ..) both
  have counts := cover.counts C lo hi sub lost pr
    (by rw [mul_assoc,mul_assoc,eq,mul_one_div]) scale.mesh.le
  obtain ⟨mesh,actual⟩ := chain.mesh scale counts pg (by positivity) size
  have av : |stride * clockShift (axis j) side positive w| = stride * w := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    rcases clock_sign (axis j) side positive w with h|h <;>
      simp only [h,abs_neg,abs_of_pos pw]
  exact ⟨z,n',X,Y,U,fix',sub,idx,by rw [av]; exact brief,by rw [av]; exact lost,
    pair,test',C,V,agree,counts.1,chain,mesh,actual⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
