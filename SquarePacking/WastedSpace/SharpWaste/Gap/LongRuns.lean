module

public import SquarePacking.WastedSpace.SharpWaste.Gap.LongBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous long finite differences at the prescribed step
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

open Typical ThreeAngles Spans.Joint FourAngles

/-- Keep the physical measures and the two long lower bounds with
the very same selections used by the signed width law. -/
def LongRuns {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L)
    (δ p x q S σ B η τ y l u z i j w ε : ℝ) :=
  2 * (q * (1 / x ^ 6)) < p ∧
    ∃ s v M α N k K J A ρ ξ D h γ Z : ℝ,
      ∃ (f : Matched P x s v δ M α N k K J A ρ ξ D h γ Z) (R : Index f → Work),
        RunBudget f R p q S σ η ∧
        RunBand f R true p q y l u (B * x ^ 12) (η * x ^ 24) (τ * x ^ 12) ∧
        RunBand f R false p q z i j (B * x ^ 12) (η * x ^ 24) (τ * x ^ 12) ∧
        ∀ dir, FieldControl f R dir p q S η ∧
          longFloor p q x w S η ε ≤ longDifference f R dir p q w

/-- The long finite difference lower bound (6) on both principal
bands. At fixed m the error ε is arbitrary. After normalization by
the step, transition height and x^24, the lower coefficient is
(4 - 4ε)(S - 20η - 2ε), where η = 10(S + 1)/m. -/
theorem long_runs {r B ε : ℝ} {m : ℕ} (hr : 0 < r) (hu : r < 1)
    (big : 1 ≤ B) (pe : 0 < ε) (small : ε ≤ 1) (pm' : 0 < m) (ma : 1 ≤ m * optimizer r) :
    let S : ℝ := 2 * (1 - r) / optimizer r ^ 2
    let η : ℝ := 10 * (S + 1) / m
    ∃ σ ∈ Ioc 0 ε, ∃ q ∈ Ioc 0 ε, ∃ τ ∈ Ioc 0 (ε / (m * optimizer r)),
      ∀ᶠ k : ℕ in atTop,
      let L := (k : ℝ) + r
      let x := rootScale L
      let a := optimizer r
      ∀ {n : ℕ} (P : Packing (Fin n) L L), P.UsesAtMost 3 →
        P.waste ≤ (coefficientAt r + σ) * L ^ (3 / 5 : ℝ) →
        ∃ δ p σ' e : ℝ, ∃ positive : Bool, 0 < δ ∧ δ ≤ slopeCutoffAngle ∧
          0 < p ∧ σ' ∈ Ioc 0 e ∧ e ∈ Ioc 0 ε ∧ ClockBoard P δ p x a r q B σ' e positive ∧
          let w := x ^ 12 / (m * a)
          w ∈ Ioc 0 (x ^ 12) ∧ ∃ y l u z i j,
            ClockSection P δ p x a r σ' B w e positive .vertical y l u ∧
            ClockSection P δ p x a r σ' B w e positive .horizontal z i j ∧
            (z + L / 8 ≤ l ∨ u + L / 8 ≤ z) ∧
            MeshWidths P δ p y l u w (η * x ^ 24) .vertical ∧
            MeshWidths P δ p z i j w (η * x ^ 24) .horizontal ∧
            LongRuns P δ p x q S σ' B η τ y l u z i j w ε := by
  intro S η
  obtain ⟨σ,pos,q,pq,τ,pt,run⟩ := mesh_runs hr hu (zero_lt_one.trans_le big) pe pm' ma
  obtain ⟨C,pc,total⟩ := total_flux
  let a := optimizer r
  let M := coefficientAt r + 1
  have pa : 0 < a := optimizer_pos hu
  have pm : 0 < (m : ℝ) := by exact_mod_cast pm'
  have ps : 0 < S := by unfold S; have := sub_pos.mpr hu; have := optimizer_pos hu; positivity
  have pη : 0 ≤ η := by unfold η; positivity
  have grow := root_grows hr
  have size : Tendsto (fun k : ℕ => (k : ℝ) + r) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right hr.le) tendsto_natCast_atTop_atTop
  refine ⟨σ,pos,q,pq,τ,pt,?_⟩
  filter_upwards [run,size.eventually (eventually_ge_atTop 1),
    grow.eventually (eventually_ge_atTop 1),grow.eventually (eventually_ge_atTop (C * M / ε)),
    grow.eventually (eventually_ge_atTop (4 * (m * a) / ε))] with k board hl hx large wide
  intro L x a' n P three low
  obtain ⟨δ,p,σ',e,sign,hp,cap,pp,cs,ce,clock,step,y,l,u,z,i,j,row,col,far,wh,wv,runs⟩ :=
    board P three low
  have sep := runs.1
  have px : 0 < x := zero_lt_one.trans_le hx
  have nl : 0 ≤ L := zero_le_one.trans hl
  obtain ⟨s,v,M',α,N,k',K,J,A,ρ,ξ,D,h,γ,Z,f,R,budget,control,rb,cb⟩ :=
    runs.fields nl hp cap px
  let w := x ^ 12 / (m * a)
  have wall : 4 ≤ ε * w := by
    unfold w
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact (div_le_iff₀' pe).mp (wide.trans (le_self_pow₀ hx (by decide : 12 ≠ 0)))
  have st : τ * x ^ 12 ≤ ε * w := by
    apply (mul_le_mul_of_nonneg_right pt.2 (pow_nonneg px.le 12)).trans_eq
    change ε / (m * a) * x ^ 12 = ε * (x ^ 12 / (m * a))
    ring
  have cap' : δ ≤ π / 8 := by unfold slopeCutoffAngle at cap; linarith [pi_pos]
  have cost : C * P.waste ≤ ε * x ^ 24 := by
    have bound : P.waste ≤ M * x ^ 18 := by
      rw [(root_laws hl).2.1] at low
      exact low.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (pos.2.trans small))
        (by positivity))
    have scaled : C * M ≤ ε * x ^ 6 :=
      (div_le_iff₀' pe).mp (large.trans (le_self_pow₀ hx (by decide : 6 ≠ 0)))
    apply (mul_le_mul_of_nonneg_left bound pc.le).trans
    linarith only [mul_le_mul_of_nonneg_right scaled (pow_nonneg px.le 18)]
  have flux (d) := (total P nl hp cap' d).trans (ENNReal.ofReal_le_ofReal cost)
  refine ⟨δ,p,σ',e,sign,hp,cap,pp,cs,ce,clock,step,y,l,u,z,i,j,row,col,far,wh,wv,sep,
    s,v,M',α,N,k',K,J,A,ρ,ξ,D,h,γ,Z,f,R,budget,rb,cb,fun dir => ⟨control dir,?_⟩⟩
  cases dir
  · exact cb.long_bound col wv budget nl hp cap px pq.1.le sep pη step big pt.1.le pe small
      (cs.2.trans ce.2) st wall (flux _)
  exact rb.long_bound row wh budget nl hp cap px pq.1.le sep pη step big pt.1.le pe small
    (cs.2.trans ce.2) st wall (flux _)

end SquarePacking.WastedSpace.SharpWaste.Gap
