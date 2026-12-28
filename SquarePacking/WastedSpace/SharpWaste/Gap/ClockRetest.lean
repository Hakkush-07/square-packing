module

public import SquarePacking.WastedSpace.SharpWaste.Gap.RestartRuns
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reapplying the field differences at a coarser displacement -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work}
    {p q S σ η : ℝ}

open FourAngles

/-- Enlarging the width allowance changes just the two caps.
All time measures, leaf errors and adjusted windows stay fixed. -/
theorem RunBudget.widen {η' : ℝ} (run : RunBudget f R p q S σ η)
    (sep : 2 * (q * (1 / x ^ 6)) < p) (le : η ≤ η') :
    RunBudget f R p q S σ η' := by
  obtain ⟨start,stop,adj,prep,⟨ν,law,tot⟩,leaves,high,rest⟩ := run
  have cap := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (add_le_add
    (le_refl (4 * (S * x ^ 24))) (mul_le_mul_of_nonneg_right le
      (show 0 ≤ x ^ 24 by positivity))) (sub_nonneg.mpr sep.le))
  exact ⟨start,stop,adj,prep,⟨ν,law,fun j => (tot j).trans cap⟩,leaves,
    fun j => (high j).trans cap,rest⟩

set_option maxHeartbeats 1100000 in
-- Both directional difference proofs share one dependent family of cuts and fields.
/-- Choose the test denominator m before the sampling mesh. For any
finer family the clock supplies sections at the test step too. Only
the sections used for the lower bounds are reselected. -/
theorem retest_floors {r₀ B C : ℝ} {m : ℕ} (hu : r₀ < 1) (big : 1 ≤ B)
    (pc : 0 < C) (four : 4 ≤ m) (ma : 1 ≤ m * optimizer r₀) :
    let a := optimizer r₀
    let S : ℝ := 2 * (1 - r₀) / a ^ 2
    let η : ℝ := 10 * (S + 1) / m
    let ζ := 1 / (m : ℝ)
    ∃ ε > (0 : ℝ), ∀ q ∈ Ioc 0 ε, ∀ᶠ x : ℝ in atTop,
    ∀ {n : ℕ} {L s r δ M α N k K J A ρ ξ D h γ Z : ℝ} {P : Packing (Fin n) L L}
      {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z} {R : Index f → Work}
      {p σ e η' : ℝ} {positive : Bool},
      1 ≤ L → x = rootScale L → P.waste ≤ C * x ^ 18 → 0 < δ → δ ≤ slopeCutoffAngle →
      0 < p → σ ∈ Ioc 0 e → e ∈ Ioc 0 ε → η' ≤ η →
      ClockBoard P δ p x a r₀ q B σ e positive → RunBudget f R p q S σ η' →
      let w := x ^ 12 / (m * a)
      RunBudget f R p q S σ η ∧ 2 * (q * (1 / x ^ 6)) < p ∧
      (∀ j, longFloor p q x w S η ζ ≤ longDifference f R j p q w ∧
        restartFloor p q x w S η ζ ≤ restartDifference f R j p q w) ∧
      ∀ j, (∫⁻ u, lineFlux ((axis j).sectionVelocity (capVelocity P.pinwheelCompletion δ)) u) ≤
        ENNReal.ofReal (x ^ 24) := by
  intro a S η ζ
  have pa : 0 < a := optimizer_pos hu
  have ps : 0 < S := by unfold S; have := sub_pos.mpr hu; positivity
  have pB := zero_lt_one.trans_le big
  have pm' : 0 < m := by omega
  have pm : 0 < (m : ℝ) := by positivity
  have pn : 0 < η := by unfold η; positivity
  have pz : 0 < ζ := by unfold ζ; positivity
  have sz : ζ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast four)
  have unit : ζ ≤ 1 := by linarith
  let v : ℝ := 2 * (S + 1) / m
  have pv : 0 < v := by unfold v; positivity
  obtain ⟨_,τ,E,_,_,_,_,pt,st,te,lim,pe,_,one,ve,fee,bin,ne⟩ := mesh_sizes pa ps pB pz pm
  obtain ⟨R₀,pr,select⟩ := section_runs
  obtain ⟨N₀,pn₀,paths⟩ := neighbor_paths pc
  obtain ⟨V,pv₀,total⟩ := total_flux
  let ε := min (min E (ζ ^ 2)) (min (√(2 * a) / 8) (2 * a * ζ / (2 * √(2 * a) + 1)))
  refine ⟨ε,by unfold ε; positivity,?_⟩
  intro q hq
  have pq := hq.1
  have sq : q ≤ √(2 * a) / 8 := hq.2.trans
    ((min_le_right ..).trans (min_le_left ..))
  filter_upwards [eventually_ge_atTop (2 : ℝ),eventually_ge_atTop (1 / ζ),
    eventually_ge_atTop (8 * B),eventually_ge_atTop (72 / v),
    eventually_ge_atTop (2 * (R₀ * C * τ + 3 * C) / (η * τ)),
    eventually_ge_atTop (V * C / ζ),eventually_ge_atTop (N₀ / ζ),
    eventually_ge_atTop (8 * √(2 * a)),eventually_ge_atTop (4 * a / (√(2 * a) / 2)),
    eventually_ge_atTop (2 * a / q),eventually_ge_atTop (8 * (m * a) / (ζ * √(2 * a))),
    eventually_ge_atTop (4 * (m * a) / ζ)] with x hx large room wide rate cost nsize radius
      horiz slope tall wall
  intro n L s r δ M α N k K J A ρ ξ D h γ Z P f R p σ e η' positive
    hl scale waste hp cap pp cs ce le clock run w
  have nl := zero_le_one.trans hl
  have hx' : 1 ≤ x := by linarith
  have px := zero_lt_one.trans_le hx'
  have ce' : e ≤ E := ce.2.trans ((min_le_left ..).trans (min_le_left ..))
  have tiny : e ≤ ζ ^ 2 := ce.2.trans ((min_le_left ..).trans (min_le_right ..))
  have ez : e ≤ ζ := tiny.trans (by nlinarith)
  have se := cs.2.trans ce'
  have es := cs.2.trans ez
  have shape := (le_div_iff₀ (by positivity : 0 < 2 * √(2 * a) + 1)).mp
    (cs.2.trans (ce.2.trans ((min_le_right ..).trans (min_le_right ..))))
  have step : w ∈ Ioc 0 (x ^ 12) := ⟨by unfold w; positivity,div_le_self (by positivity) ma⟩
  have period : w * (a / x ^ 12) = ζ := by unfold w ζ; field_simp
  have time : τ * x ^ 12 ≤ ζ * w := by
    apply (mul_le_mul_of_nonneg_right te (pow_nonneg px.le 12)).trans_eq
    unfold w
    ring
  have edge : 4 ≤ ζ * w := by
    unfold w
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact (div_le_iff₀' pz).mp (wall.trans (le_self_pow₀ hx' (by decide : 12 ≠ 0)))
  have sq' : 4 * q ≤ √(2 * a) / 2 := by linarith only [sq]
  have sep : 2 * (q * (1 / x ^ 6)) < p := by
    rw [← mul_assoc,← mul_div_assoc,mul_one]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith only [pq,sq'.trans clock.1.1])
  have budget := run.widen sep le
  obtain ⟨nt,tb,single,speed,upper,back⟩ := clock.return_angles hu pm pz hl scale hx
    (se.trans one) sq shape radius horiz slope pq tall period
  have hs : δ ≤ π / 8 := by unfold slopeCutoffAngle at cap; linarith [pi_pos]
  have price : V * P.waste ≤ ζ * x ^ 24 := by
    have scaled := (div_le_iff₀' pz).mp (cost.trans (le_self_pow₀ hx' (by decide : 6 ≠ 0)))
    apply (mul_le_mul_of_nonneg_left waste pv₀.le).trans
    linarith only [mul_le_mul_of_nonneg_right scaled (pow_nonneg px.le 18)]
  have flux (d) := (total P nl hp hs d).trans (ENNReal.ofReal_le_ofReal price)
  have labels : N₀ * x ^ 23 ≤ ζ * x ^ 24 := by
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀' pz).mp nsize) (pow_nonneg px.le 23)]
  have side : L = x ^ 30 := by rw [scale]; exact (root_laws hl).1
  have losses := run_losses pr pc pn pt ((mul_le_mul_of_nonneg_right se
    (by positivity : 0 ≤ τ + 9)).trans fee) hx' rate waste
  have fit : 8 / (m : ℝ) * (S + 1) + v ≤ η := by unfold v η; exact le_of_eq (by ring)
  have size := (div_le_iff₀' pv).mp (wide.trans (le_self_pow₀ hx' (by decide : 12 ≠ 0)))
  have test {y l u : ℝ} {j : Bool}
      (sec : ClockSection P δ p x a r₀ σ B w e positive (axis j) y l u) :
      longFloor p q x w S η ζ ≤ longDifference f R j p q w ∧
      SweptFloor f R j y l u p q w S η ζ := by
    obtain ⟨short,width⟩ := sec.mesh_widths nl hp cap pa hu px pp clock.1.2 pm' ce.1
      (se.trans one) step period
      (by exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left ce' pm.le)).trans bin)
      ((mul_le_mul_of_nonneg_left ce' pm.le).trans ne) size
    have band := select (j := j) nl hp cap px pa hu pp clock.1 pq sq' pB
      (cut_room side hx' room) pn pt st (by positivity : 0 < 8 / (m : ℝ)) lim cs.1
      (se.trans one) (se.trans ve) fit losses budget sec short
    refine ⟨band.long_bound sec width budget nl hp cap px pq.le sep pn.le step big pt.le
      pz unit es time edge (flux _),?_⟩
    intro region mregion sweep
    have hy : y ∈ Icc 0 L := ⟨by linarith [sec.1.1],by linarith [sec.1.2]⟩
    obtain ⟨E,me,ce',err⟩ := budget.2.2.2.1.2.2.2 (!j)
    obtain ⟨D₀,entry,W,mw,toll,X,mx,cx,safe⟩ := paths (j := j)
      (f j).flow (f (!j)).flow hx step nl budget.1 budget.2.1 hy waste hp cap nt tb
      sep single speed me ce' err
    exact (band.restart_bound sec budget (budget.fields nl hp cap px sep _) nl hp cap hx
      pq.le pp sep pn.le step pt.le ce.1.le pz sz es ez tiny period upper large time
      back (flux _) ⟨D₀,entry,W,mw,toll,X,mx,cx.trans (ENNReal.ofReal_le_ofReal labels),safe⟩
      region mregion sweep).lower sep step.1.le pz.le sz pn.le ps.le
  obtain ⟨y,l,u,z,i,j,row,col,_⟩ := clock.2.2.2 w ⟨step.1.le,step.2⟩
  have hor := test (j := true) row
  have ver := test (j := false) col
  refine ⟨budget,sep,?_,fun j => (flux (axis j)).trans (ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_left (by positivity) unit))⟩
  rintro (_|_)
  · exact ⟨ver.1,hor.2.total⟩
  exact ⟨hor.1,ver.2.total⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
