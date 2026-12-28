module

public import SquarePacking.WastedSpace.SharpWaste.Gap.LongRuns
public import SquarePacking.WastedSpace.SharpWaste.Gap.RestartLocal
public import SquarePacking.WastedSpace.SharpWaste.Gap.ReturnAngles
public import SquarePacking.WastedSpace.SharpWaste.Gap.NeighborScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Long and restarted lower bounds on a common pair of bands -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

open Typical ThreeAngles Spans.Joint FourAngles

/-- Local data retained after selecting both cuts on one board. -/
def RunData {n : ℕ} {L x s v δ M α N k K J A ρ ξ D h γ Z : ℝ} {P : Packing (Fin n) L L}
    (f : Matched P x s v δ M α N k K J A ρ ξ D h γ Z) (R : Index f → Work)
    (p q S σ B η τ y l u z i j w ε ζ : ℝ) :=
  RunBudget f R p q S σ η ∧
  RunBand f R true p q y l u (B * x ^ 12) (η * x ^ 24) (τ * x ^ 12) ∧
  RunBand f R false p q z i j (B * x ^ 12) (η * x ^ 24) (τ * x ^ 12) ∧
  SweptFloor f R true y l u p q w S η ζ ∧ SweptFloor f R false z i j p q w S η ζ ∧
  ∀ dir, FieldControl f R dir p q S η ∧
    longFloor p q x w S η ε ≤ longDifference f R dir p q w ∧
    restartFloor p q x w S η ζ ≤ restartDifference f R dir p q w

def RestartRuns {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L)
    (δ p x q S σ B η τ y l u z i j w ε ζ : ℝ) :=
  2 * (q * (1 / x ^ 6)) < p ∧
    ∃ s v M α N k K J A ρ ξ D h γ Z : ℝ,
      ∃ (f : Matched P x s v δ M α N k K J A ρ ξ D h γ Z) (R : Index f → Work),
        RunData f R p q S σ B η τ y l u z i j w ε ζ

set_option maxHeartbeats 900000 in
-- The two estimates share one dependent family of windows and two chosen cuts.
/-- Both physical estimates (6) and (8), on the very same windows.
The tolerance in the long estimate can be arbitrarily small at fixed
mesh. The transverse coefficient loses 2208(S + 1)/m. -/
theorem restart_runs {r B ε : ℝ} {m : ℕ} (hr : 0 < r) (hu : r < 1)
    (big : 1 ≤ B) (pe : 0 < ε) (four : 4 ≤ m) (ma : 1 ≤ m * optimizer r) :
    let S : ℝ := 2 * (1 - r) / optimizer r ^ 2
    let η : ℝ := 10 * (S + 1) / m
    ∃ ε' ∈ Ioc 0 ε, ∃ σ ∈ Ioc 0 ε', ∃ q ∈ Ioc 0 ε', ∃ τ ∈ Ioc 0 (ε' / (m * optimizer r)),
      ∀ᶠ k : ℕ in atTop,
      let L := (k : ℝ) + r
      let x := rootScale L
      let a := optimizer r
      ∀ {n : ℕ} (P : Packing (Fin n) L L), P.UsesAtMost 3 →
        P.waste ≤ (coefficientAt r + σ) * L ^ (3 / 5 : ℝ) →
        ∃ δ p σ' e : ℝ, ∃ positive : Bool, 0 < δ ∧ δ ≤ slopeCutoffAngle ∧
          0 < p ∧ σ' ∈ Ioc 0 e ∧ e ∈ Ioc 0 ε' ∧ ClockBoard P δ p x a r q B σ' e positive ∧
          let w := x ^ 12 / (m * a)
          w ∈ Ioc 0 (x ^ 12) ∧ ∃ y l u z i j,
            ClockSection P δ p x a r σ' B w e positive .vertical y l u ∧
            ClockSection P δ p x a r σ' B w e positive .horizontal z i j ∧
            (z + L / 8 ≤ l ∨ u + L / 8 ≤ z) ∧
            MeshWidths P δ p y l u w (η * x ^ 24) .vertical ∧
            MeshWidths P δ p z i j w (η * x ^ 24) .horizontal ∧
            RestartRuns P δ p x q S σ' B η τ y l u z i j w ε' (1 / m) := by
  intro S η
  let a := optimizer r
  let ζ := 1 / (m : ℝ)
  let M := coefficientAt r + 1
  have pa : 0 < a := optimizer_pos hu
  have pm' : 0 < m := by omega
  have pm : 0 < (m : ℝ) := by exact_mod_cast pm'
  have pf : 0 < M := add_pos (mul_pos (by norm_num) pa) zero_lt_one
  have ps : 0 < S := by unfold S; have := sub_pos.mpr hu; have := optimizer_pos hu; positivity
  have pη : 0 ≤ η := by unfold η; positivity
  have pz : 0 < ζ := by unfold ζ; positivity
  have sz : ζ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast four)
  let ε' := min ε (min (ζ ^ 2) (min (√(2 * a) / 8) (2 * a * ζ / (2 * √(2 * a) + 1))))
  have pe' : 0 < ε' := by unfold ε'; positivity
  have ez : ε' ≤ ζ ^ 2 := (min_le_right ..).trans (min_le_left ..)
  have es : ε' ≤ ζ := ez.trans (by nlinarith)
  have small := es.trans (sz.trans (by norm_num : (1 : ℝ)/4 ≤ 1))
  have eq' : ε' ≤ √(2 * a) / 8 := (min_le_right ..).trans
    ((min_le_right ..).trans (min_le_left ..))
  have eps : ε' ≤ 2 * a * ζ / (2 * √(2 * a) + 1) := (min_le_right ..).trans
    ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨σ,pos,q,pq,τ,pt,run⟩ := long_runs hr hu big pe' small pm' ma
  obtain ⟨N,pn,paths⟩ := neighbor_paths pf
  obtain ⟨C,pc,total⟩ := total_flux
  have grow := root_grows hr
  have size : Tendsto (fun k : ℕ => (k : ℝ) + r) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right hr.le) tendsto_natCast_atTop_atTop
  refine ⟨ε',⟨pe',min_le_left ..⟩,σ,pos,q,pq,τ,pt,?_⟩
  filter_upwards [run,size.eventually (eventually_ge_atTop 1),
    grow.eventually (eventually_ge_atTop 2),grow.eventually (eventually_ge_atTop (1 / ζ)),
    grow.eventually (eventually_ge_atTop (C * M / ζ)),grow.eventually (eventually_ge_atTop (N / ζ)),
    grow.eventually (eventually_ge_atTop (8 * √(2 * a))),
    grow.eventually (eventually_ge_atTop (4 * a / (√(2 * a) / 2))),
    grow.eventually (eventually_ge_atTop (2 * a / q)),
    grow.eventually (eventually_ge_atTop (8 * (m * a) / (ζ * √(2 * a))))]
    with k board hl hx large csize nsize radius wide low' tall
  intro L x a' n P three low
  obtain ⟨δ,p,σ',e,sign,hp,cap,pp,cs,ce,clock,step,y,l,u,z,i,j,row,col,far,wh,wv,runs⟩ :=
    board P three low
  obtain ⟨sep,s,v,M',α,N',k',K,J,A,ρ,ξ,D,h,γ,Z,f,R,budget,rb,cb,fields⟩ := runs
  let w := x ^ 12 / (m * a)
  have px : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hx
  have hx' : 1 ≤ x := le_trans (by norm_num : (1 : ℝ) ≤ 2) hx
  have nl : 0 ≤ L := zero_le_one.trans hl
  have period : w * (a / x ^ 12) = ζ := by unfold w ζ; field_simp
  have se := cs.2.trans ce.2
  have st : τ * x ^ 12 ≤ ζ * w := by
    apply (mul_le_mul_of_nonneg_right pt.2 (pow_nonneg px.le 12)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right es step.1.le)
    change ε' / (m * a) * x ^ 12 ≤ ε' * (x ^ 12 / (m * a))
    exact le_of_eq (by ring)
  have shape := (le_div_iff₀ (by positivity : 0 < 2 * √(2 * a) + 1)).mp (se.trans eps)
  obtain ⟨nt,tb,single,speed,upper,wall⟩ := clock.return_angles hu pm pz hl rfl hx
    (se.trans small) (pq.2.trans eq') shape radius wide low' pq.1 tall period
  have hs : δ ≤ π / 8 := by unfold slopeCutoffAngle at cap; linarith [pi_pos]
  have bound : P.waste ≤ M * x ^ 18 := by
    rw [(root_laws hl).2.1] at low
    exact low.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (pos.2.trans small))
      (by positivity))
  have cost : C * P.waste ≤ ζ * x ^ 24 := by
    have scaled : C * M ≤ ζ * x ^ 6 :=
      (div_le_iff₀' pz).mp (csize.trans (le_self_pow₀ hx' (by decide : 6 ≠ 0)))
    apply (mul_le_mul_of_nonneg_left bound pc.le).trans
    linarith only [mul_le_mul_of_nonneg_right scaled (pow_nonneg px.le 18)]
  have flux (d) := (total P nl hp hs d).trans (ENNReal.ofReal_le_ofReal cost)
  have labels : N * x ^ 23 ≤ ζ * x ^ 24 := by
    have scaled : N ≤ ζ * x := (div_le_iff₀' pz).mp nsize
    linarith only [mul_le_mul_of_nonneg_right scaled (pow_nonneg px.le 23)]
  have restart {y l u : ℝ} {dir : Bool}
      (band : RunBand f R dir p q y l u (B * x ^ 12) (η * x ^ 24) (τ * x ^ 12))
      (sec : ClockSection P δ p x a r σ' B w e sign (axis dir) y l u) :
      SweptFloor f R dir y l u p q w S η ζ := by
    intro region mregion sweep
    have hy : y ∈ Icc 0 L := ⟨by linarith [sec.1.1],by linarith [sec.1.2]⟩
    obtain ⟨E,me,ce',err⟩ := budget.2.2.2.1.2.2.2 (!dir)
    obtain ⟨cost,entry,W,mw,fee,X,mx,cx,safe⟩ := paths (j := dir)
      (f dir).flow (f (!dir)).flow hx step nl budget.1 budget.2.1 hy bound hp cap nt tb
      sep single speed me ce' err
    exact (band.restart_bound sec budget (fields (!dir)).1 nl hp cap hx pq.1.le pp sep pη step
      pt.1.le ce.1.le pz sz (se.trans es) (ce.2.trans es) (ce.2.trans ez) period upper large st
      wall (flux _) ⟨cost,entry,W,mw,fee,X,mx,
        cx.trans (ENNReal.ofReal_le_ofReal labels),safe⟩ region mregion sweep).lower
      sep step.1.le pz.le sz pη ps.le
  have hor := restart (dir := true) (y := y) (l := l) (u := u) rb row
  have ver := restart (dir := false) (y := z) (l := i) (u := j) cb col
  have both : ∀ dir, restartFloor p q x w S η ζ ≤ restartDifference f R dir p q w :=
    Bool.rec (motive := fun dir =>
      restartFloor p q x w S η ζ ≤ restartDifference f R dir p q w) hor.total ver.total
  exact ⟨δ,p,σ',e,sign,hp,cap,pp,cs,ce,clock,step,y,l,u,z,i,j,row,col,far,wh,wv,sep,
    s,v,M',α,N',k',K,J,A,ρ,ξ,D,h,γ,Z,f,R,budget,rb,cb,hor,ver,fun dir =>
      ⟨(fields dir).1,(fields dir).2,both dir⟩⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
