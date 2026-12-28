module

public import SquarePacking.WastedSpace.SharpWaste.Gap.StripParameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Full velocity on exceptional strips of a near-sharp packing -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint FourAngles

/-- The outward span and every permitted strip use the original
selection for the signed width law and all four variation estimates. -/
def StripRuns {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L)
    (r H ε θ e q τ : ℝ) (m : ℕ) :=
  let x := rootScale L
  let a := optimizer r
  let S : ℝ := 2 * (1 - r) / a ^ 2
  let η : ℝ := 10 * (S + 1) / m
  let B := H + 14
  let w := x ^ 12 / (m * a)
  ∃ δ p σ b : ℝ, ∃ positive : Bool, 0 < δ ∧ δ ≤ slopeCutoffAngle ∧ 0 < p ∧
    σ ∈ Ioc 0 b ∧ b ∈ Ioc 0 e ∧ ClockBoard P δ p x a r q B σ b positive ∧
    w ∈ Ioc 0 (x ^ 12) ∧ ∃ y l u z i j sign,
      ClockSection P δ p x a r σ B w b positive .vertical y l u ∧
      ClockSection P δ p x a r σ B w b positive .horizontal z i j ∧
      |sign| = 1 ∧ (∀ v ∈ Icc l u, L / 8 ≤ sign * (v - z)) ∧
      MeshWidths P δ p y l u w (η * x ^ 24) .vertical ∧
      MeshWidths P δ p z i j w (η * x ^ 24) .horizontal ∧
      2 * (q * (1 / x ^ 6)) < p ∧
      ∃ s v M α N k K J A ρ ξ D h γ Z : ℝ,
        ∃ (f : Matched P x s v δ M α N k K J A ρ ξ D h γ Z) (R : Index f → Work),
          RunData f R p q S σ B η τ y l u z i j w e (1 / m) ∧
          StripControl P (f false).flow x z sign H θ ε

set_option maxHeartbeats 1000000 in
-- The signed shift law and the two strip tests share a dependent choice of windows.
/-- Uniform small-error form of (12). The strip tolerance is chosen
before the mesh, and the board tolerance may be made arbitrarily small
at each sufficiently fine mesh. -/
theorem strip_runs {r H ε : ℝ} (hr : 0 < r) (hu : r < 1) (ph : 0 ≤ H) (pe : 0 < ε) :
    ∃ θ ∈ Ioc (0 : ℝ) 1, ∀ᶠ m : ℕ in atTop, ∀ κ > (0 : ℝ),
      ∃ e ∈ Ioc 0 κ, ∃ σ ∈ Ioc 0 e, ∃ q ∈ Ioc 0 e, ∃ τ ∈ Ioc 0 (e / (m * optimizer r)),
      ∀ᶠ k : ℕ in atTop, let L := (k : ℝ) + r
      ∀ {n : ℕ} (P : Packing (Fin n) L L), P.UsesAtMost 3 →
        P.waste ≤ (coefficientAt r + σ) * L ^ (3 / 5 : ℝ) → StripRuns P r H ε θ e q τ m := by
  let a := optimizer r
  let c := √(2 * a) / 2
  let D := 2 * √(2 * a)
  let S : ℝ := 2 * (1 - r) / a ^ 2
  let M := coefficientAt r + 1
  have pa : 0 < a := optimizer_pos hu
  have pd : 0 < D := by unfold D; positivity
  have ps : 0 < S := by unfold S; have := sub_pos.mpr hu; positivity
  have pm : 0 < M := add_pos (mul_pos (by norm_num) pa) zero_lt_one
  obtain ⟨θ,pt,uniform⟩ := strip_tolerance (a := a) ps.le pd pm pe ph
  have pos := pt.1
  obtain ⟨C,pc,total⟩ := total_flux
  obtain ⟨V,pv,travel⟩ := uniform_travel
  refine ⟨θ,pt,?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / a)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (10 * (S + 1) / θ))]
    with m four high fine
  intro κ pk
  have ma := (div_le_iff₀ pa).mp high
  have pma := zero_lt_one.trans_le ma
  have nm : 0 < (m : ℝ) := pos_of_mul_pos_left pma pa.le
  have nη : 10 * (S + 1) / m ≤ θ := (div_le_iff₀' nm).mpr ((div_le_iff₀ pos).mp fine)
  have nζ : 1 / (m : ℝ) ≤ θ := (div_le_iff₀' nm).mpr
    (le_trans (by linarith : 1 ≤ 10 * (S + 1)) ((div_le_iff₀ pos).mp fine))
  let γ := min κ (θ / (m * a))
  have pg : 0 < γ := by unfold γ; positivity
  obtain ⟨e,ce,σ,cs,q,cq,τ,ct,run⟩ :=
    restart_runs hr hu (by linarith : 1 ≤ H + 14) pg four ma
  have rate : e ≤ θ / (m * a) := ce.2.trans (min_le_right ..)
  have small := rate.trans (div_le_self pt.1.le ma)
  refine ⟨e,⟨ce.1,ce.2.trans (min_le_left ..)⟩,σ,cs,q,cq,τ,ct,?_⟩
  have grow := root_grows hr
  have size : Tendsto (fun k : ℕ => (k : ℝ) + r) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right hr.le) tendsto_natCast_atTop_atTop
  filter_upwards [run,size.eventually (eventually_ge_atTop 1),
    grow.eventually (eventually_ge_atTop 2),grow.eventually (eventually_ge_atTop (1 / θ)),
    grow.eventually (eventually_ge_atTop (2 * D)),grow.eventually (eventually_ge_atTop (4 * a / c)),
    grow.eventually (eventually_ge_atTop (2 * a / q)),
    grow.eventually (eventually_ge_atTop (m * a / θ)),
    grow.eventually (eventually_ge_atTop (Classical.choose raw_total * M)),
    grow.eventually (eventually_ge_atTop (C * M / (θ / 6))),
    grow.eventually (eventually_ge_atTop (8 * (H + 14 + 2 * V * M)))]
    with k board hl hx big rad wide tall mesh raw line dist
  intro L n P three low
  let x := rootScale L
  have one : 1 ≤ x := by linarith
  have px := zero_lt_one.trans_le one
  have nl : 0 ≤ L := zero_le_one.trans hl
  have root := (root_laws hl).2.1
  have wx : L ^ (1 / 5 : ℝ) = x ^ 6 := by
    rw [show x = rootScale L from rfl,rootScale,← Real.rpow_mul_natCast nl]
    norm_num
  obtain ⟨δ,p,σ',b,positive,hp,cap,pp,sp,ep,clock,step,y,l,u,z,i,j,row,col,far,wh,wv,
    sep,s,v,M',α,N,k',K,J,A,ρ,ξ,F,h,g,Z,f,R,data⟩ := board P three low
  have hs : δ ≤ π / 8 := by unfold slopeCutoffAngle at cap; linarith [pi_pos]
  have height := clock.1
  obtain ⟨_,_,_,_,_,_,_,_,_,bundle⟩ := clock.2.2.1
  have cut : 1 / x ^ 2 ≤ δ := (cap_from_bundle bundle).1
  have hd : D ≤ x := (show D ≤ 2 * D by linarith).trans rad
  obtain ⟨_,nt,_,_,single⟩ := clock_angles pa one hd wide wx cut height clock.2.1
  have tilt : p ≤ δ / 2 := by
    apply le_trans _ (div_le_div_of_nonneg_right cut (by norm_num : (0 : ℝ) ≤ 2))
    apply le_of_mul_le_mul_right _ (show 0 < x ^ 6 by positivity)
    rw [show 1 / x ^ 2 / 2 * x ^ 6 = x ^ 4 / 2 by field_simp]
    linarith only [height.2,rad.trans (le_self_pow₀ one (by decide : 4 ≠ 0))]
  have tb : 2 * a / x ^ 12 ≤ q * (1 / x ^ 6) := by
    have key := (div_le_iff₀' cq.1).mp (tall.trans (le_self_pow₀ one (by decide : 6 ≠ 0)))
    field_simp
    linarith only [key]
  have capW : P.waste ≤ M * x ^ 18 := by
    rw [← root]
    exact low.trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (cs.2.trans (small.trans pt.2))) (by positivity))
  have flux : C * P.waste ≤ θ / 6 * x ^ 24 := by
    have key := (div_le_iff₀' (by positivity : 0 < θ / 6)).mp
      (line.trans (le_self_pow₀ one (by decide : 6 ≠ 0)))
    apply (mul_le_mul_of_nonneg_left capW pc.le).trans
    linarith only [mul_le_mul_of_nonneg_right key (pow_nonneg px.le 18)]
  obtain ⟨sign,orient,apart⟩ := outward_direction one ph pv.le (root_laws hl).1 dist capW far
  refine ⟨δ,p,σ',b,positive,hp,cap,pp,sp,ep,clock,step,y,l,u,z,i,j,sign,row,col,orient,
    fun t ht => (apart t ht).1,wh,wv,sep,s,v,M',α,N,k',K,J,A,ρ,ξ,F,h,g,Z,f,R,data,?_⟩
  have sσ := sp.2.trans ep.2
  obtain ⟨time,scale,grow',wall⟩ := strip_step hx pt.1 ma mesh (sσ.trans rate)
    (ct.2.trans (div_le_div_of_nonneg_right small pma.le))
  have len : (S - θ) * x ^ 24 ≤ j - i := by
    have le : S - θ ≤ (j - i) / x ^ 24 :=
      by linarith only [(abs_le.mp col.2.2.1.2.2.2.2.2.1).1,sσ.trans small]
    exact (le_div_iff₀ (by positivity)).mp le
  intro ι I
  exact uniform data.1 data.2.2.1 data.2.2.2.1 col.2.1 wv nl root one big capW hp cap
    cq.1.le sep height.2 ((div_le_iff₀ (by positivity)).mpr height.1) tilt single nt tb
    ⟨sp.1.le,sσ.trans small⟩ ⟨by positivity,nη⟩ ⟨by positivity,nζ⟩ step ct.1.le time scale
    grow' wall (raw.trans (le_self_pow₀ one (by decide : 3 ≠ 0)))
    ⟨by linarith [col.1.1],by linarith [col.1.2]⟩ len orient (fun t ht => (apart t ht).2)
    (travel P nl hp hs (f true).flow)
    ((total P nl hp hs _).trans (ENNReal.ofReal_le_ofReal flux)) I

end SquarePacking.WastedSpace.SharpWaste.Gap
