module

public import SquarePacking.WastedSpace.SharpWaste.Gap.SweptTotal
public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceReturns
public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A cubic bound on the swept integral from local rectangle estimates -/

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

/-- The three tests use the same mesh and the same rectangle scale. They
share one label test and one global variation budget. In each family
the geometry and high occupancy determine the local waste estimate. -/
theorem sampled_swept {r₀ H ε sign θ q' D₀ u' e' β radius err W pad width ζ : ℝ}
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
    (len : b = g / (d : ℝ)) (sb : b ≤ 1 / 4) (fine : 1 / (d : ℝ) ≤ b ^ 3)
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
    (tests : ReturnTests f R p q S σ y β D' b err width U) :
    (∑ i ∈ Msh.nodes.wholeStarts, Msh.sweptValue β (b ^ 2) pad (64 * D') i (i + g)) ≤
      ENNReal.ofReal ((43 + 1016 * S + 156 / a + 2 * π * (8 + 180 * S)) * b ^ 3 * x ^ 24) := by
  have depth : 40 ≤ D' := by
    obtain ⟨_,_,_,_,_,_,bound,_⟩ := tests
    exact bound
  let m := 17 * b * x ^ 12 / a
  have hl := zero_le_one.trans hL
  have hx' : 1 ≤ x := by linarith
  have px := zero_lt_one.trans_le hx'
  have pb : 0 < b := len.symm ▸ (by positivity : 0 < g / (d : ℝ))
  have size : L = x ^ 30 := by rw [scale]; exact (root_laws hL).1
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
  have big : 25600 * √(2 * a) * S ≤ b * x ^ 6 :=
    (mul_le_mul_of_nonneg_left (by linarith : S ≤ 128 * S + 1) (by positivity)).trans extra
  have flow : g * (∫⁻ t, lineFlux (returnVelocity P δ) t) ≤ ENNReal.ofReal (b ^ 3 * x ^ 24) := by
    have small : ζ ≤ b ^ 3 := by linarith only [cheap,ne,mul_nonneg pa.le ne]
    rw [mul_assoc] at flux
    exact ((le_mul_of_one_le_left zero_le (by norm_num : (1 : ℝ≥0∞) ≤ 24)).trans flux).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right small (by positivity)))
  have fg : (1 : ℝ≥0∞) ≤ g := by exact_mod_cast pg
  have flow' := ((le_mul_of_one_le_left zero_le fg).trans flow).trans (ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ pb.le one)))
  have balance := Msh.swept_balance ready scale opt band hL clock small cover str thin outward
    nh st time off span hy board test step pw hx' pa ps pp pk pd pg wide large len one fine half
    window ne flux base pos na.1 na.2 cheap cost lo big flow' nm (by norm_num : (0 : ℝ) ≤ 17) le_rfl
  have across := Msh.across_returns ready hl size clock.cut.2 data.1 data.2 hy str thin outward
    nh st board test step span off hx' pa ps pp clock.1 pg pk pd pb one fine half nm
    (M₀ := 17) le_rfl pw window pos na.1 time.1.le cost low extra flow
  apply Msh.swept_total pa ps pb px (Msh.traceValue β (b ^ 2) m (64 * D')) balance across
  intro I j family
  have kind : (I ⊆ Msh.nodes.wholeStarts \ Msh.gaps.image (· + 1) ∧ j = g) ∨
      (I ⊆ Msh.gaps ∧ j ≤ 1 + g) := by
    rcases family with ⟨rfl,rfl⟩ | ⟨rfl,hj⟩
    · exact .inl ⟨fun i hi => Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1,(Finset.mem_sdiff.mp hi).2⟩,rfl⟩
    exact .inr ⟨Finset.Subset.refl _,by omega⟩
  exact Msh.sampled_returns ready data.2 data.1 hl clock.cut.2 hy board test hx pa ps pk pd pg
    len sb step small clock.1 reach na ⟨time.1.le,nt⟩ le_rfl fine meshSmall
    window flow kind fineStep history nw mu tests

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
