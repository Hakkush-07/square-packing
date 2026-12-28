module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceTests
public import SquarePacking.WastedSpace.SharpWaste.Gap.WasteChoice
public import SquarePacking.WastedSpace.SharpWaste.Gap.PhaseSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous choice of the label test and the return estimates -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

namespace TraceGrid

/-- Fix a positive lower bound on the normalized block length and a
patch radius in units of x¹². Choose the history tolerance before
the mesh, then the clock accuracy after the mesh. The resulting
label test fits the sampling allowance and works for all three families. -/
theorem return_tests {r₀ B C d b₀ radius : ℝ} (hu : r₀ < 1) (big : 1 ≤ B)
    (pc : 0 < C) (pd : 0 < d) (pb : 0 < b₀) (pr : 0 < radius) :
    let a := optimizer r₀
    let S := 2 * (1 - r₀) / a ^ 2
    ∃ ω > (0 : ℝ), ∀ η ∈ Ioc 0 ω, ∃ ε > (0 : ℝ), ∀ q ∈ Ioc 0 ε, ∀ᶠ x : ℝ in atTop,
    ∀ {n : ℕ} {L s r δ M α N k K J A ρ ξ D h γ Z : ℝ} {P : Packing (Fin n) L L}
      {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z} {R : Index f → Work}
      {p σ e β y : ℝ} {positive : Bool},
      1 ≤ L → x = rootScale L → P.waste ≤ C * x ^ 18 → 0 < p → |β| = p →
      4 * p ≤ 1 / x ^ 2 → σ ∈ Ioc 0 e → e ∈ Ioc 0 ε → y ∈ Icc 0 L →
      ClockBoard P δ p x a r₀ q B σ e positive → RunBudget f R p q S σ η →
      ∃ U : Set ℝ, MeasurableSet U ∧
        ENNReal.ofReal (2 * (2 * (radius * x ^ 12))) * volume U ≤
          ENNReal.ofReal (ω * x ^ 12) * ENNReal.ofReal (η * x ^ 24 / 4) ∧
        ∀ b ≥ b₀, ∀ err ≤ ω, ReturnTests f R p q S σ y β (d * x ^ 12) b err (ω * x ^ 12) U := by
  intro a S
  have pa : 0 < a := optimizer_pos hu
  have ps : 0 < S := by unfold S; have := sub_pos.mpr hu; positivity
  let Z₀ := 144 * S + 1
  have pz : 0 < Z₀ := by unfold Z₀; positivity
  let c := √(2 * a) / 2
  have pos : 0 < c := by unfold c; positivity
  let κ := min (1 / 32) (b₀ ^ 3 / (1620000 * Z₀))
  have pk : 0 < κ := by unfold κ; positivity
  have price : κ * (1620000 * Z₀) ≤ b₀ ^ 3 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  obtain ⟨ν,hν,ε₀,pe,control⟩ := waste_scales hu big pc pd pz pk
  have pv := hν.1
  let ω := min ε₀ (ν ^ 3 * (d * Z₀) / 28 / (14 * Z₀ + 7))
  have po : 0 < ω := by unfold ω; positivity
  have fee : (14 * Z₀ + 7) * ω ≤ ν ^ 3 * (d * Z₀) / 28 :=
    (le_div_iff₀' (by positivity)).mp (min_le_right ..)
  refine ⟨ω,po,?_⟩
  intro η hη
  have pn := hη.1
  let ε := min ε₀ (ω * η / (32 * radius))
  have cut : ε ≤ ε₀ := min_le_left ..
  refine ⟨ε,by unfold ε; positivity,?_⟩
  intro q hq
  obtain ⟨V,pV,total⟩ := total_flux
  have pt := traceConstant_pos
  filter_upwards [control q ⟨hq.1,hq.2.trans cut⟩,
    readings_sample pc (by positivity : 0 < 1 / c) (by positivity : 0 < κ ^ 4) pn pr po,
    eventually_ge_atTop (8 : ℝ),eventually_ge_atTop (40 / d),
    eventually_ge_atTop (4 * (1 / c) / d),eventually_ge_atTop (28 * 13 * 196 / ν ^ 3),
    eventually_ge_atTop (1 / ω),eventually_ge_atTop (V * C / ω),
    eventually_ge_atTop (14 * traceConstant * C / b₀ ^ 3),
    eventually_ge_atTop (16 * π * Z₀ / b₀)]
      with x paid labels hx deep wide rate large flux small extra
  intro n L s r δ M α N k K J A ρ ξ D h γ Z P f R p σ e β y positive
    hl scale waste pp eq tilt cs ce hy clock run
  have hx' : 1 ≤ x := by linarith
  have px := zero_lt_one.trans_le hx'
  have lo : 1 / x ^ 2 ≤ δ := by rw [scale]; exact clock.cut.1
  have hp := lt_of_lt_of_le (by positivity) lo
  have cap := clock.cut.2
  have size : L = x ^ 30 := by rw [scale]; exact (root_laws hl).1
  have leaf : 32 * radius * σ ≤ ω * η :=
    (le_div_iff₀' (by positivity)).mp (cs.2.trans (ce.2.trans (min_le_right ..)))
  obtain ⟨U,mu,width,read⟩ := labels size waste lo cap pp cs.1.le leaf hy run
  obtain ⟨B₀,nb,budget,enough⟩ := paid hl scale waste hp cap pp eq cs ⟨ce.1,ce.2.trans cut⟩
    (hη.2.trans (min_le_left ..)) clock run
  obtain ⟨period,fit,rise⟩ := trace_tilt (β := β) hx pd pos (by rwa [eq])
    (by rw [eq]; exact clock.1.1) wide rate pv
  have depth := (div_le_iff₀' pd).mp (deep.trans (le_self_pow₀ hx' (by decide : 12 ≠ 0)))
  have hs : δ ≤ π / 8 := by unfold slopeCutoffAngle at cap; linarith [pi_pos]
  have flow : (∫⁻ u, lineFlux (returnVelocity P δ) u) ≤ ENNReal.ofReal (ω * x ^ 24) := by
    apply (total P (zero_le_one.trans hl) hp hs .vertical).trans
    apply ENNReal.ofReal_le_ofReal
    apply (mul_le_mul_of_nonneg_left waste pV.le).trans
    have amount := (div_le_iff₀' po).mp (flux.trans (le_self_pow₀ hx' (by decide : 6 ≠ 0)))
    linarith only [mul_le_mul_of_nonneg_right amount (pow_nonneg px.le 18)]
  refine ⟨U,mu,width,?_⟩
  intro b ge err le
  refine ⟨1 / c,1 / x ^ 6,κ,κ ^ 4,ν,B₀,depth,by positivity,by positivity,pk,
    min_le_left ..,by linarith [show 0 ≤ κ ^ 4 by positivity],period,fit,read,pv,hν.2,
    nb,budget,fun _ ht _ base => trace_area hx' pz po large fee le ht base flow,rise,enough,?_,?_⟩
  · have amount := (div_le_iff₀' (by positivity)).mp
      (small.trans (le_self_pow₀ hx' (by decide : 6 ≠ 0)))
    change 810000 * κ * (Z₀ * x ^ 24) + _ ≤ _
    linarith only [mul_le_mul_of_nonneg_right amount (pow_nonneg px.le 18),
      mul_le_mul_of_nonneg_left waste pt.le,mul_le_mul_of_nonneg_right price (pow_nonneg px.le 24),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pb.le ge 3) (pow_nonneg px.le 24)]
  exact ((div_le_iff₀' pb).mp (extra.trans (le_self_pow₀ hx' (by decide : 2 ≠ 0)))).trans
    (mul_le_mul_of_nonneg_right ge (sq_nonneg x))

end TraceGrid

end SquarePacking.WastedSpace.SharpWaste.Gap
