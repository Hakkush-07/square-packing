module

public import SquarePacking.WastedSpace.SharpWaste.Gap.EndTransport
public import SquarePacking.WastedSpace.SharpWaste.Gap.EndTraces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The terminal estimate in the original coordinates -/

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

open TraceGrid

/-- An initially eligible window whose image starts deep enough in the
final run is counted by both estimates, at the two physical sections. -/
theorem end_match {m pad w : ℝ} {i j : ℕ} {V : Set ℝ}
    (pair : TransversePair (f true).flow (f false).flow) (nm : 0 ≤ m) (nw : 0 ≤ w)
    (keep : V ⊆ Msh.trimmed pad w i j)
    (deep : ∀ z ∈ V,
      let u := carryX (f true).flow (f false).flow (Msh.labelsAt i) (Msh.labelsAt j) z
      Icc (u - m) (u + w + m) ⊆ (Msh.intervals j).run side) :
    V ⊆ Msh.anchors i w \ Msh.survivors pad w i j ∧
    carryX (f true).flow (f false).flow (Msh.labelsAt i) (Msh.labelsAt j) '' V ⊆
      Msh.returnCore m w j i := by
  constructor
  · intro z hz
    apply Msh.swept_paid pad nw (keep hz).1.1
    exact deep z hz ⟨sub_le_self _ nm,
      (le_add_of_nonneg_right nw).trans (le_add_of_nonneg_right nm)⟩
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨deep z hz,?_⟩
  rw [Snapshot.pull,mem_preimage,pair.carry_undo]
  intro hit
  have reach : z ∈ reaches w ((Msh.intervals i).run side) :=
    ⟨z,hit,le_rfl,le_add_of_nonneg_right nw⟩
  apply (keep hz).1.1.2
  cases side
  · exact .inl reach
  exact .inr reach

/-- The low-angle term, coordinate changes and residuals on covered paths
are already paid. Only the discrepancy in high turns remains. The choice
of Q can be made separately on each block after seeing its history. -/
theorem end_prediction {β radius err W pad width D' σ r₀ H ε q' D₀ u' e' : ℝ}
    {k' : ℕ} {U : Set ℝ} {positive : Bool}
    (ready : Ready P δ x p a S η τ radius err W pad d k')
    (scale : x = rootScale L) (opt : a = optimizer r₀)
    (band : PhaseBand P r₀ H ε β) (hL : 1 ≤ L)
    (clock : ClockBoard P δ p x a r₀ q' D₀ u' e' positive)
    (small : 4 * p ≤ 1 / x ^ 2) (cover : u - l + 4 * p * L ≤ H * x ^ 24)
    (off : Msh.OffReadings (4 * a / x ^ 12)) (span : u - l ≤ (S + 1) * x ^ 24)
    (hy : y ∈ Icc 0 L) (board : Icc 0 L ⊆ Icc s r)
    (test : ∀ z, ok z → FlightTest (f true).flow (f false).flow r y (radius * x ^ 12)
      (1 / x ^ 2) (x ^ 11) width U z)
    (hx : 8 ≤ x) (pa : 0 < a) (ps : 0 < S) (pk : 0 < stride) (pd : 0 < d) (pg : 0 < g)
    (len : b = g / (d : ℝ)) (sb : b ≤ 1 / 4) (step : |stride * v| = x ^ 12 / (d * a))
    (reach : b ≤ radius * a) (fine : 1 / (d : ℝ) ≤ b ^ 3)
    (window : 64 * D' ≤ 2 * b ^ 2 * x ^ 12 / a)
    (fineStep : 1 ≤ d * a) (history : Msh.history ≤ ENNReal.ofReal (err * x ^ 36))
    (flux : (∫⁻ t, lineFlux (returnVelocity P δ) t) ≤ ENNReal.ofReal (b ^ 3 * x ^ 24))
    (nw : 0 ≤ width) (mu : MeasurableSet U)
    (tests : ReturnTests f R p q S σ y β D' b err width U)
    (pos : 0 ≤ ε) (na : 0 ≤ η) (cheap : err ≤ b ^ 3) (price : lowPrice a S ε η x d ≤ b)
    {I : Finset ℕ} (sub : I ⊆ Msh.nodes.wholeStarts) (last : ∀ i ∈ I, i + g ≠ Msh.nodes.m)
    {V : ℕ → Set ℝ} (mv : ∀ i ∈ I, MeasurableSet (V i))
    (keep : ∀ i ∈ I, V i ⊆ Msh.trimmed pad (64 * D') i (i + g))
    (deep : ∀ i ∈ I, ∀ z ∈ V i,
      let u := carryX (f true).flow (f false).flow (Msh.labelsAt i) (Msh.labelsAt (i + g)) z
      let m := 50 * b ^ 2 * x ^ 12 / a
      Icc (u - m) (u + 64 * D' + m) ⊆ (Msh.intervals (i + g)).run side)
    {Q : ℕ → ℝ → ℝ} (mq : ∀ i ∈ I, Measurable (Q i)) :
    let F := (f true).flow
    let G := (f false).flow
    let c := Msh.labelsAt
    let cut := 4 * a / x ^ 12
    let low := fun i => physicalTurns F G (phaseSource P β cut) (c i) (c (i + g))
    let raw := fun i => physicalTurns F G (binarySource P β cut) (c i) (c (i + g))
    let phase := fun i z => Msh.character β i z * gridPhase (Q i z)
    (∑ i ∈ I, ∫⁻ z in V i, ENNReal.ofReal (pairMean (phase i) (offsetPairs (64 * D')) z)) ≤
      ENNReal.ofReal ((9 + 1024 * S + 2 * π) * b ^ 3 * x ^ 24) +
      ENNReal.ofReal (4 * π) * ∑ i ∈ I, ∫⁻ z in windowPoints (64 * D') (V i),
        ENNReal.ofReal |raw i z - (Q i z + low i z)| := by
  intro F G c cut low raw phase
  let w := 64 * D'
  let m := 50 * b ^ 2 * x ^ 12 / a
  have pw : 0 < w := by
    obtain ⟨_,_,_,_,_,_,large,_⟩ := tests
    unfold w
    linarith
  have hl := zero_le_one.trans hL
  have px : 0 < x := by linarith
  have pb : 0 < b := len.symm ▸ (by positivity : 0 < g / (d : ℝ))
  have data : |β| = p ∧ PhaseAngles P δ cut β := by
    unfold cut
    subst x a
    have facts := band clock small
    exact ⟨facts.1,facts.2.1⟩
  have pp : 0 < p := by rw [← data.1]; exact data.2.1.trans_le data.2.2.1
  have pair : TransversePair F G := matched_transverse f hl
    ((data.2.1.trans_le data.2.2.1).trans_le data.2.single.1) clock.cut.2 false
  have inside := fun i hi => (Msh.end_match (m := m) pair (by unfold m; positivity) pw.le
    (keep i hi) (deep i hi)).2
  have pulled := Msh.end_transport ready hl clock.cut.2 data.1 data.2 pk pd hy board test step
    span off pw sub mv keep inside mq
  have smallFlux := flux.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left
    (by positivity) (pow_le_one₀ pb.le (by linarith : b ≤ 1))))
  have drift := Msh.padded_low ready scale opt band hL clock small cover hy pw px pa ps pp
    clock.1.2 pk pd window pos na smallFlux sub (V := V)
    (fun i hi => (keep i hi).trans Msh.trimmed_padded)
  let J := I.image (· + g)
  have prior (j) (hj : j ∈ J) : ∃ i ∈ Msh.nodes.wholeStarts, i + g = j := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact ⟨i,sub hi,rfl⟩
  have skip : Msh.nodes.m ∉ J := by
    intro hit
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp hit
    exact last i hi eq
  have trace := Msh.end_traces ready data.2 data.1 hl clock.cut.2 hy board test hx pa ps pk pd pg
    len sb step small clock.1 reach fine window fineStep history flux nw mu tests prior skip
  have inj : InjOn (fun i => i + g) ↑I := fun _ _ _ _ h => Nat.add_right_cancel h
  simp only [J,Finset.sum_image inj,Nat.add_sub_cancel] at trace
  have bound : b ^ 2 * lowPrice a S ε η x d * x ^ 24 ≤ b ^ 3 * x ^ 24 := by
    rw [pow_succ b 2]
    gcongr
  apply pulled.trans
  have charge := drift.trans (ENNReal.ofReal_le_ofReal bound)
  apply (add_le_add (add_le_add trace (mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right cheap (by positivity))) _))
    (mul_le_mul_right (add_le_add charge le_rfl) _)).trans_eq
  rw [mul_add (ENNReal.ofReal _),← add_assoc,← mul_assoc (ENNReal.ofReal _) 2]
  rw [← ENNReal.ofReal_ofNat (n := 2)]
  simp (disch := positivity) only [← ENNReal.ofReal_mul,← ENNReal.ofReal_add]
  congr 1
  · congr 1; ring
  · congr 2; ring

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
