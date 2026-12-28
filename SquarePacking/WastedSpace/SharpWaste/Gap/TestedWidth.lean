module

public import SquarePacking.WastedSpace.SharpWaste.Gap.EntryPrice
public import SquarePacking.WastedSpace.SharpWaste.Gap.MeshDelay
public import SquarePacking.WastedSpace.SharpWaste.Gap.DirectWidth
public import SquarePacking.WastedSpace.SharpWaste.Gap.SampledSwept
public import SquarePacking.WastedSpace.SharpWaste.Gap.EndPrediction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Total width of tested windows on growing blocks -/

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

private theorem width_price (pa : 0 < a) (ps : 0 < S) (pb : 0 < b) (px : 0 < x) {T : ℝ≥0∞}
    (cost : ENNReal.ofReal (b ^ 2 / 12288) * T ≤
      ENNReal.ofReal ((43 + 1016 * S + 156 / a + 2 * π * (8 + 180 * S)) * b ^ 3 * x ^ 24) +
      (ENNReal.ofReal ((9 + 1024 * S + 2 * π) * b ^ 3 * x ^ 24) +
        ENNReal.ofReal (4 * π) * ENNReal.ofReal ((1 + 180 * S) * b ^ 3 * x ^ 24))) :
    T ≤
      ENNReal.ofReal (12288 * (52 + 2040 * S + 156 / a + 2 * π * (11 + 540 * S)) * b * x ^ 24) := by
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr
    (by positivity : 0 < b ^ 2 / 12288)).ne' ENNReal.ofReal_ne_top).mp
  apply cost.trans_eq
  simp (disch := positivity) only [← ENNReal.ofReal_mul,← ENNReal.ofReal_add]
  congr 1
  ring

/-- On growing blocks, starting positions whose windows end deep in the high run
and fit in its pullback have total width at most a constant times the
block duration times the strip scale. The initial run needs room for one
window. The separation of first visits follows from the block error. -/
theorem tested_width {r₀ H ε sign θ q' D₀ u' e' β radius err W pad width ζ : ℝ}
    {D' σ : ℝ} {k' : ℕ} {U : Set ℝ} {positive : Bool}
    (ready : Ready P δ x p a S η τ radius err W pad d k')
    (scale : x = rootScale L) (opt : a = optimizer r₀)
    (band : PhaseBand P r₀ H ε β) (hL : 1 ≤ L)
    (clock : ClockBoard P δ p x a r₀ q' D₀ u' e' positive)
    (small : 4 * p ≤ 1 / x ^ 2) (cover : u - l + 4 * p * L ≤ H * x ^ 24)
    (str : StripControl P (f false).flow x y sign H θ ε)
    (thin : Thin Msh.gaps Msh.gapStart Msh.gapEnd x H θ)
    (outward : ∀ z ∈ insideSpan L y side, sign * (z - y) ≤ 0)
    (nh : 0 ≤ H) (st : θ ∈ Ioc 0 1) (time : τ ∈ Ioc 0 (1 / ((stride * d : ℕ) * a)))
    (off : Msh.OffReadings (4 * a / x ^ 12)) (span : u - l ≤ (S + 1) * x ^ 24)
    (hy : y ∈ Icc 0 L) (board : Icc 0 L ⊆ Icc s r)
    (test : ∀ z, ok z → FlightTest (f true).flow (f false).flow r y (radius * x ^ 12)
      (1 / x ^ 2) (x ^ 11) width U z)
    (step : |stride * v| = x ^ 12 / (d * a)) (hx : 8 ≤ x) (pa : 0 < a) (ps : 0 < S)
    (pk : 0 < stride) (pd : 0 < d) (pg : 0 < g)
    (wide : d * a ≤ x) (large : 2 * (d * a) + 6 ≤ b ^ 3 * x)
    (len : b = g / (d : ℝ)) (sb : b ≤ 1 / 128) (fine : 1 / (d : ℝ) ≤ b ^ 3)
    (meshSmall : (256 * S + 1) * b ^ 2 ≤ 1) (reach : b ≤ radius * a)
    (window : 64 * D' ≤ 2 * b ^ 2 * x ^ 12 / a)
    (ne : 0 ≤ ζ) (flux : 24 * g * (∫⁻ t, lineFlux (returnVelocity P δ) t) ≤
      ENNReal.ofReal (ζ * x ^ 24))
    (base : Msh.blockHistory ≤ ENNReal.ofReal (2 * ζ * x ^ 36))
    (pos : 0 ≤ ε) (na : η ∈ Icc 0 b) (nt : τ ≤ b)
    (cheap : 16 * (a + 1) * ζ ≤ b ^ 3) (cost : err ∈ Icc 0 (b ^ 3))
    (low : lowPrice a (128 * S + 1) ε (η + 2 * τ) x d ≤ b)
    (extra : 25600 * √(2 * a) * (128 * S + 1) ≤ b * x ^ 6)
    (fineStep : 1 ≤ d * a) (history : Msh.history ≤ ENNReal.ofReal (err * x ^ 36))
    (nw : 0 ≤ width) (mu : MeasurableSet U)
    (tests : ReturnTests f R p q S σ y β D' b err width U)
    {I : Finset ℕ} (sub : I ⊆ Msh.nodes.wholeStarts) (growth : I ⊆ Msh.growth)
    (last : ∀ i ∈ I, i + g ≠ Msh.nodes.m)
    {V : ℕ → Set ℝ} (mv : ∀ i ∈ I, MeasurableSet (V i))
    (keep : ∀ i ∈ I, V i ⊆ Msh.trimmed pad (64 * D') i (i + g))
    (deep : ∀ i ∈ I, ∀ z ∈ V i,
      let u := carryX (f true).flow (f false).flow (Msh.labelsAt i) (Msh.labelsAt (i + g)) z
      let m := 50 * b ^ 2 * x ^ 12 / a
      Icc (u - m) (u + 64 * D' + m) ⊆ (Msh.intervals (i + g)).run side)
    (broad : b ^ 2 * x ^ 12 / a ≤ 64 * D')
    (room : ∀ i ∈ I, ENNReal.ofReal (64 * D') ≤ volume ((Msh.intervals i).run side))
    (regular : ∀ i ∈ I, Msh.blockError i ≤ ENNReal.ofReal (b ^ 2 / 128))
    (inside : ∀ i ∈ I, ∀ z ∈ V i, Icc z (z + 64 * D') ⊆ Msh.blockRun i g) :
    (∑ i ∈ I, volume (V i)) ≤
      ENNReal.ofReal (12288 * (52 + 2040 * S + 156 / a + 2 * π * (11 + 540 * S)) * b * x ^ 24) := by
  have depth : 40 ≤ D' := by
    obtain ⟨_,_,_,_,_,_,bound,_⟩ := tests
    exact bound
  let m := 50 * b ^ 2 * x ^ 12 / a
  have hl := zero_le_one.trans hL
  have hx' : 1 ≤ x := by linarith
  have px := zero_lt_one.trans_le hx'
  have pb : 0 < b := len.symm ▸ (by positivity : 0 < g / (d : ℝ))
  have data : |β| = p ∧ PhaseAngles P δ (4 * a / x ^ 12) β := by
    subst x a
    have facts := band clock small
    exact ⟨facts.1,facts.2.1⟩
  have pp : 0 < p := by rw [← data.1]; exact data.2.1.trans_le data.2.2.1
  have pw : 0 < 64 * D' := by linarith
  have nm : 0 ≤ m := by unfold m; positivity
  have one : b ≤ 1 := by linarith
  have half : 1 / (d : ℝ) ≤ 1 / 2 := by
    linarith only [fine,pow_le_of_le_one pb.le one (by decide : 3 ≠ 0),sb]
  have lo : lowPrice a S ε η x d ≤ b := by
    have := time.1
    have := na.1
    apply le_trans _ low
    unfold lowPrice
    gcongr <;> linarith [time.1]
  have flow : g * (∫⁻ t, lineFlux (returnVelocity P δ) t) ≤ ENNReal.ofReal (b ^ 3 * x ^ 24) := by
    have small : ζ ≤ b ^ 3 := by linarith only [cheap,ne,mul_nonneg pa.le ne]
    rw [mul_assoc] at flux
    exact ((le_mul_of_one_le_left zero_le (by norm_num : (1 : ℝ≥0∞) ≤ 24)).trans flux).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right small (by positivity)))
  have fg : (1 : ℝ≥0∞) ≤ g := by exact_mod_cast pg
  have quarter : b ≤ 1 / 4 := by linarith
  have flow' := (le_mul_of_one_le_left zero_le fg).trans flow
  have pair : TransversePair (f true).flow (f false).flow := matched_transverse f hl
    ((data.2.1.trans_le data.2.2.1).trans_le data.2.single.1) clock.cut.2 false
  have angle : p ≤ π := by
    have hs := clock.cut.2
    unfold slopeCutoffAngle at hs
    linarith only [hs,data.1,data.2.2.2.1,pi_pos]
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top flow'
  have lag := fun i hi z hz =>
    Msh.mesh_delay pair px pa pp angle clock.1.1 pk pd pb sb fine fin (sub hi) (growth hi)
      (regular i hi) broad (room i hi) (keep i hi hz).1.1 (inside i hi z hz)
  have mq := fun i (_ : i ∈ I) => Msh.entryTurns_measurable pair β i
  have start := fun i hi => (Msh.end_match (m := m) pair nm pw.le (keep i hi) (deep i hi)).1
  have paid := direct_width (b := b) (D := Msh.character β) (Q := Msh.entryTurns β) pw
    (fun _ _ => leafCharacter_measurable hl (f false).flow β _)
    (fun _ _ _ => norm_flightCharacter ..) mq mv start (fun i hi z hz =>
      Msh.entry_delay_on_mesh ready hl clock.cut.2 data.1 data.2 hy board test step (sub hi)
        hx' pa pd wide large len pb sb clock.1 ((keep i hi).trans Msh.trimmed_padded) hz
        (lag i hi z hz))
  have swept := Msh.sampled_swept ready scale opt band hL clock small cover str thin outward
    nh st time off span hy board test step hx pa ps pk pd pg wide large len quarter fine
    meshSmall reach window ne flux base pos na nt cheap cost low extra fineStep history nw mu tests
  have terminal := Msh.end_prediction ready scale opt band hL clock small cover off span hy
    board test hx pa ps pk pd pg len quarter step reach fine window fineStep history flow' nw mu
    tests pos na.1 cost.2 lo sub last mv keep deep mq
  have price := Msh.entry_price ready hl clock.cut.2 data.1 data.2 hy board test step pw hx'
    pa ps pp clock.1.2 pk pd pg wide large len one fine half ne flux base cheap sub growth mv keep
  apply width_price pa ps pb px
  exact paid.trans (add_le_add ((Finset.sum_le_sum_of_subset sub).trans swept)
    (terminal.trans (add_le_add le_rfl (mul_le_mul_right price _))))


end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
