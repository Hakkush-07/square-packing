module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ReturnBudget
public import SquarePacking.WastedSpace.SharpWaste.Gap.SweptPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The cubic balance on the sampled mesh, with the high initial traces isolated -/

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

open FourAngles

/-- The grid can be read on either side. Choose the one that points
away from the observed band for the missing-strip estimate. -/
theorem outward_span (L y sign : ℝ) :
    ∃ side, ∀ z ∈ insideSpan L y side, sign * (z - y) ≤ 0 := by
  rcases le_total 0 sign with h|h
  · exact ⟨false,fun z hz => mul_nonpos_of_nonneg_of_nonpos h
      (sub_nonpos.mpr (show z ∈ Ioo 0 y from hz).2.le)⟩
  exact ⟨true,fun z hz => mul_nonpos_of_nonpos_of_nonneg h
    (sub_nonneg.mpr (show z ∈ Ioo y L from hz).1.le)⟩

variable {pad w radius err W β width ζ : ℝ} {k' : ℕ} {U : Set ℝ}

/-- Every ordinary block is tested, even if its neighbor is missing.
The only remaining readings are inside the initial high intervals of
reset blocks and gaps, after trimming a margin on the block scale.
The cubic error is uniform in both meshes. -/
theorem swept_balance {r₀ H ε sign θ q' D' u' e' m M₀ : ℝ} {positive : Bool}
    (ready : Ready P δ x p a S η τ radius err W pad d k')
    (scale : x = rootScale L) (opt : a = optimizer r₀)
    (band : PhaseBand P r₀ H ε β) (hL : 1 ≤ L)
    (clock : ClockBoard P δ p x a r₀ q' D' u' e' positive)
    (small : 4 * p ≤ 1 / x ^ 2) (cover : u - l + 4 * p * L ≤ H * x ^ 24)
    (str : StripControl P (f false).flow x y sign H θ ε)
    (thin : Thin Msh.gaps Msh.gapStart Msh.gapEnd x H θ)
    (outward : ∀ z ∈ insideSpan L y side, sign * (z - y) ≤ 0)
    (nh : 0 ≤ H) (st : θ ∈ Ioc 0 1) (time : τ ∈ Ioc 0 (1 / ((stride * d : ℕ) * a)))
    (off : Msh.OffReadings (4 * a / x ^ 12)) (span : u - l ≤ (S + 1) * x ^ 24)
    (hy : y ∈ Icc 0 L) (board : Icc 0 L ⊆ Icc s r)
    (test : ∀ z, ok z → FlightTest (f true).flow (f false).flow r y (radius * x ^ 12)
      (1 / x ^ 2) (x ^ 11) width U z)
    (step : |stride * v| = x ^ 12 / (d * a)) (pw : 0 < w)
    (hx : 1 ≤ x) (pa : 0 < a) (ps : 0 < S) (pp : 0 < p)
    (pk : 0 < stride) (pd : 0 < d) (pg : 0 < g)
    (wide : d * a ≤ x) (large : 2 * (d * a) + 6 ≤ b ^ 3 * x)
    (len : b = g / (d : ℝ)) (sb : b ≤ 1) (fine : 1 / (d : ℝ) ≤ b ^ 3)
    (half : 1 / (d : ℝ) ≤ 1 / 2) (window : w ≤ 2 * b ^ 2 * x ^ 12 / a)
    (ne : 0 ≤ ζ) (flux : 24 * g * (∫⁻ t, lineFlux (returnVelocity P δ) t) ≤
      ENNReal.ofReal (ζ * x ^ 24))
    (base : Msh.blockHistory ≤ ENNReal.ofReal (2 * ζ * x ^ 36))
    (pos : 0 ≤ ε) (na : 0 ≤ η) (narrow : η ≤ b)
    (cheap : 16 * (a + 1) * ζ ≤ b ^ 3) (cost : err ∈ Icc 0 (b ^ 3))
    (low : lowPrice a S ε η x d ≤ b)
    (extra : 25600 * √(2 * a) * S ≤ b * x ^ 6)
    (flux' : (∫⁻ t, lineFlux (returnVelocity P δ) t) ≤ ENNReal.ofReal (x ^ 24))
    (nm : 0 ≤ m) (nM : 0 ≤ M₀) (margin : m ≤ M₀ * b * x ^ 12 / a) :
    let R := Msh.traceValue β (b ^ 2) m w
    (∑ i ∈ Msh.nodes.wholeStarts, Msh.sweptValue β (b ^ 2) pad w i (i + g)) ≤
      ((∑ i ∈ Msh.nodes.wholeStarts \ Msh.growth, R i (i + g)) + ∑ i ∈ Msh.gaps, R i (i+1)) +
        ENNReal.ofReal ((12 + 168 * S + 2 * π * (5 + 180 * S) +
          (10 * S + 1 / a) * (4 + 4 * M₀)) * b ^ 3 * x ^ 24) := by
  intro R
  have hl := zero_le_one.trans hL
  have px := zero_lt_one.trans_le hx
  have pb : 0 < b := len.symm ▸ (by positivity : 0 < g / (d : ℝ))
  have sideLen : L = x ^ 30 := by rw [scale]; exact (root_laws hL).1
  have data : |β| = p ∧ PhaseAngles P δ (4 * a / x ^ 12) β := by
    subst x a
    have facts := band clock small
    exact ⟨facts.1,facts.2.1⟩
  have tilt : p * x ^ 6 ≤ 2 * √(2 * a) := clock.1.2
  have cap : b ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _,pow_le_one₀ pb.le sb⟩
  have balance := Msh.coarse_balance ready hl clock.cut.2 data.1 data.2 pk pd hy board test step
    span off cap pw
  have blocks := Msh.ordinary_phase ready scale opt band hL clock small cover hy board test step pw
    hx pa ps pp tilt pk pd pg wide large len sb fine half window ne flux base pos na cheap low
    flux' (Finset.Subset.refl _)
  have gaps := Msh.gap_phase ready hl sideLen clock.cut.2 data.1 data.2 hy str thin outward nh time
    off pw px pa ps pp tilt pk pd pb sb window pos na low extra flux'
  have size := coarse_width Msh.nodes pa pb px pd len window (Msh.fine_count px pk pd)
  have returns := Msh.return_budget ready hl clock.cut.2 data.1 data.2 hy thin nh st px pa ps pp
    clock.1.1 pk pd pg len sb fine half pw.le window ne flux cheap nm nM margin
  have swept := balance.trans (swept_price px ps pb sb na narrow cost.1 cost.2 size blocks gaps)
  apply (swept.trans (add_le_add returns le_rfl)).trans_eq
  rw [add_assoc,← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
