module

public import SquarePacking.WastedSpace.SharpWaste.Gap.RegularBlocks
public import SquarePacking.WastedSpace.SharpWaste.Gap.TestTotal
public import SquarePacking.WastedSpace.SharpWaste.Gap.TestedWidth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The finite contradiction on a single sampled mesh -/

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

/-- At fixed strip parameters the coefficient on the right is independent
of the mesh. Once b is small enough, no mesh with the stated tests exists.
All growth blocks and averaging windows are selected inside the proof. -/
theorem mesh_conflict {r₀ H ε sign θ q' D₀ u' e' β radius err W pad width ζ : ℝ}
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
    (duration : t = 2 * b) (shorter : short ≤ b)
    (broad : b ^ 2 * x ^ 12 / a ≤ 64 * D') (long : 1 ≤ S * (a * x ^ 12))
    (narrow : 12288 * (52 + 2040 * S + 156 / a + 2 * π * (11 + 540 * S)) * b < S / 64) :
    False := by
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
  have flow : g * (∫⁻ t, lineFlux (returnVelocity P δ) t) ≤ ENNReal.ofReal (b ^ 3 * x ^ 24) := by
    have small : ζ ≤ b ^ 3 := by linarith only [cheap,ne,mul_nonneg pa.le ne]
    rw [mul_assoc] at flux
    exact ((le_mul_of_one_le_left zero_le (by norm_num : (1 : ℝ≥0∞) ≤ 24)).trans flux).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right small (by positivity)))
  have fg : (1 : ℝ≥0∞) ≤ g := by exact_mod_cast pg
  have flow' := (le_mul_of_one_le_left zero_le fg).trans flow
  have pair : TransversePair (f true).flow (f false).flow := matched_transverse f hl
    ((data.2.1.trans_le data.2.2.1).trans_le data.2.single.1) clock.cut.2 false
  have angle : p ≤ π := by
    have hs := clock.cut.2
    unfold slopeCutoffAngle at hs
    linarith only [hs,data.1,data.2.2.2.1,pi_pos]
  have tiny : 65536 * (S + 1) * b ≤ S := by
    linarith only [narrow,pb,show 0 ≤ S * b by positivity,show 0 ≤ 156 / a * b by positivity,
      show 0 ≤ 2 * π * (11 + 540 * S) * b by positivity]
  have interval : τ ∈ Icc 0 (b ^ 3 / a) := by
    refine ⟨time.1.le,time.2.trans ?_⟩
    have h : (d : ℝ) ≤ ((stride * d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_mul_of_pos_left d pk)
    apply le_trans _ (div_le_div_of_nonneg_right fine pa.le)
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right h pa.le)
  obtain ⟨I,sub,growth,last,room,regular,left,right⟩ :=
    Msh.regular_blocks pair px pa ps pp clock.1.2 pb sb pg pk pd len fine flow duration
      shorter span step interval window (by linarith only [tiny,ps]) long
  let C := Msh.nodes.coarse
  have trim := (Msh.grid_paths ready hl clock.cut.2 data.1 data.2 pk pd hy board test step
    span C.mono C.strict Msh.nodes.coarse_last.le).2
  have tilt : 4 * |β| ≤ velocity a x := by rw [data.1]; exact ready.tilt
  have slow (z) : |TransportDirection.vertical.sectionVelocity
      (capVelocity P.pinwheelCompletion δ) z| ≤ velocity a x := by
    simpa only [TransportDirection.sectionVelocity,abs_neg] using
      (data.2.slow hl clock.cut.2 δ (.inl rfl) z).trans tilt
  have np := zero_le_one.trans ready.size.tall
  have lowWidth := Msh.tested_lower pair hy ready.size.speed ready.small slow interval np pw.le
    px pa ps pp angle clock.1.2 pk pd len pb one window tiny
    (fun q hq => (trim q hq).trans (mul_le_mul_of_nonneg_right cost.2 (by positivity)))
    flow' sub growth regular left right
  have highWidth := Msh.tested_width ready scale opt band hL clock small cover str thin
    outward nh st time off span hy board test step hx pa ps pk pd pg wide large len sb fine
    meshSmall reach window ne flux base pos na nt cheap cost low extra fineStep history nw mu
    tests sub growth last (V := Msh.testStarts pad m (64 * D'))
    (fun i _ => Msh.testStarts_measurable pair pw.le nm pad i)
    (fun _ _ _ hz => hz.1.1) (fun _ _ _ hz => hz.2) broad room regular (fun _ _ _ hz => hz.1.2)
  have bound := lowWidth.trans highWidth
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at bound
  linarith only [bound,mul_lt_mul_of_pos_right narrow (by positivity : 0 < x ^ 24)]

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
