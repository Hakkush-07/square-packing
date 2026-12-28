module

public import SquarePacking.WastedSpace.SharpWaste.Gap.MeshSpans
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two high intervals at a prescribed rational step
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real Spans.Joint FourAngles

/-- The two bands belong to one matched family. The same cutoff q is
used in both directions. The length allowances are η x^24 and τ x^12. -/
def PrincipalRuns {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L)
    (δ p x q S σ B η τ y l u z i j : ℝ) :=
  2 * (q * (1 / x ^ 6)) < p ∧
    ∃ s v M α N k K J A ρ ξ D h γ Z : ℝ,
      ∃ (f : Matched P x s v δ M α N k K J A ρ ξ D h γ Z) (R : Index f → Work),
        RunBudget f R p q S σ η ∧
        RunBand f R true p q y l u (B * x ^ 12) (η * x ^ 24) (τ * x ^ 12) ∧
        RunBand f R false p q z i j (B * x ^ 12) (η * x ^ 24) (τ * x ^ 12)

/-- Choose the mesh before the time error. The displacement is h and
each short-width exclusion at scale 2h costs at most η x^24. The time
error on a retained leaf is at most ε h. -/
theorem mesh_runs {r B ε : ℝ} {m : ℕ} (hr : 0 < r) (hu : r < 1)
    (pB : 0 < B) (pe : 0 < ε) (pm' : 0 < m) (ma : 1 ≤ m * optimizer r) :
    let η := 10 * (2 * (1 - r) / optimizer r ^ 2 + 1) / m
    ∃ σ ∈ Ioc 0 ε, ∃ q ∈ Ioc 0 ε, ∃ τ ∈ Ioc 0 (ε / (m * optimizer r)),
      ∀ᶠ k : ℕ in atTop,
      let L := (k : ℝ) + r
      let x := rootScale L
      let a := optimizer r
      ∀ {n : ℕ} (P : Packing (Fin n) L L), P.UsesAtMost 3 →
        P.waste ≤ (coefficientAt r + σ) * L ^ (3 / 5 : ℝ) →
        ∃ δ p σ' e : ℝ, ∃ positive : Bool, 0 < δ ∧ δ ≤ slopeCutoffAngle ∧
          0 < p ∧ σ' ∈ Ioc 0 e ∧ e ∈ Ioc 0 ε ∧ ClockBoard P δ p x a r q B σ' e positive ∧
          let h := x ^ 12 / (m * a)
          h ∈ Ioc 0 (x ^ 12) ∧ ∃ y l u z i j,
            ClockSection P δ p x a r σ' B h e positive .vertical y l u ∧
            ClockSection P δ p x a r σ' B h e positive .horizontal z i j ∧
            (z + L / 8 ≤ l ∨ u + L / 8 ≤ z) ∧
            MeshWidths P δ p y l u h (η * x ^ 24) .vertical ∧
            MeshWidths P δ p z i j h (η * x ^ 24) .horizontal ∧
            PrincipalRuns P δ p x q (2 * (1 - r) / a ^ 2) σ' B η τ y l u z i j := by
  intro η
  let a := optimizer r
  let S := 2 * (1 - r) / a ^ 2
  let M := coefficientAt r + 1
  have pa : 0 < a := optimizer_pos hu
  have ps : 0 < S := by unfold S; have := sub_pos.mpr hu; positivity
  have pm : 0 < M := add_pos (mul_pos (by norm_num) pa) one_pos
  have mp : 0 < (m : ℝ) := by exact_mod_cast pm'
  have pη : 0 < η := by change 0 < 10 * (S + 1) / m; positivity
  have pt : 0 < 8 / (m : ℝ) := by positivity
  let v := 2 * (S + 1) / m
  have pv : 0 < v := by unfold v; positivity
  obtain ⟨q,τ,e,pq,qe,sq,small,pw,st,te,lim,pe',vq,one,ve,fee,bin,ne⟩ :=
    mesh_sizes pa ps pB pe mp
  have fit : 8 / (m : ℝ) * (S + 1) + v ≤ η := by
    change 8 / (m : ℝ) * (S + 1) + 2 * (S + 1) / m ≤ 10 * (S + 1) / m
    exact le_of_eq (by ring)
  obtain ⟨C,pc,select⟩ := section_runs
  obtain ⟨σ,pos,le,run⟩ := signed_width_law hr hu pq sq pB pe'
  refine ⟨σ,⟨pos,le.trans (vq.trans qe)⟩,q,⟨pq,qe⟩,τ,⟨pw,te⟩,?_⟩
  have grow := root_grows hr
  have size : Tendsto (fun k : ℕ => (k : ℝ) + r) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right hr.le) tendsto_natCast_atTop_atTop
  filter_upwards [run,size.eventually (eventually_ge_atTop 1),
    grow.eventually (eventually_ge_atTop 1),grow.eventually (eventually_ge_atTop (8 * B)),
    grow.eventually (eventually_ge_atTop (72 / v)),
    grow.eventually (eventually_ge_atTop (2 * (C * M * τ + 3 * M) / (η * τ)))]
    with k board hl hx big wide large
  intro L x a' n P three low
  have px : 0 < x := zero_lt_one.trans_le hx
  obtain ⟨side,energy,_,_⟩ := root_laws hl
  have w : P.waste ≤ M * x ^ 18 := by
    rw [energy] at low
    exact low.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (le.trans one))
      (by positivity))
  obtain ⟨δ,p,σ',sign,hp,cap,pp,cs,clock⟩ := board P three low
  let h := x ^ 12 / (m * a)
  have step : h ∈ Ioc 0 (x ^ 12) :=
    ⟨by unfold h; positivity,div_le_self (by positivity) ma⟩
  have eq : h * (a / x ^ 12) = 1 / m := by unfold h; field_simp
  have sz := (div_le_iff₀' pv).mp (wide.trans (le_self_pow₀ hx (by decide : 12 ≠ 0)))
  obtain ⟨y,l,u,z,i,j,row,col,far⟩ := clock.2.2.2 h ⟨step.1.le,step.2⟩
  have sv' := cs.2
  obtain ⟨sh,wh⟩ := row.mesh_widths (zero_le_one.trans hl) hp cap pa hu px pp clock.1.2
    pm' pe' (sv'.trans one) step eq bin ne sz
  obtain ⟨sv,wv⟩ := col.mesh_widths (zero_le_one.trans hl) hp cap pa hu px pp clock.1.2
    pm' pe' (sv'.trans one) step eq bin ne sz
  have losses := run_losses pc pm pη pw ((mul_le_mul_of_nonneg_right sv'
    (by positivity : 0 ≤ τ + 9)).trans fee) hx large w
  obtain ⟨s,r',M',α,N,k',K,J,A,ρ,ξ,D,h',γ,Z,f,R,budget⟩ :=
    clock.budget hu hl rfl pη (sv'.trans vq) small
  have sep : 2 * (q * (1 / x ^ 6)) < p := by
    have h' : 4 * q ≤ p * x ^ 6 := sq.trans clock.1.1
    rw [← mul_assoc,← mul_div_assoc,mul_one]
    exact (div_lt_iff₀ (pow_pos px _)).mpr (by linarith only [pq,h'])
  refine ⟨δ,p,σ',e,sign,hp,cap,pp,cs,⟨pe',vq.trans qe⟩,clock,step,
    y,l,u,z,i,j,row,col,far,wh,wv,sep,s,r',M',α,N,k',K,J,A,ρ,ξ,D,h',γ,Z,f,R,budget,?_,?_⟩
  · exact select (j := true) (zero_le_one.trans hl) hp cap px pa hu pp clock.1 pq sq pB
      (cut_room side hx big) pη pw st pt lim cs.1 (sv'.trans one) (sv'.trans ve) fit losses
      budget row sh
  exact select (j := false) (zero_le_one.trans hl) hp cap px pa hu pp clock.1 pq sq pB
    (cut_room side hx big) pη pw st pt lim cs.1 (sv'.trans one) (sv'.trans ve) fit losses
    budget col sv

end SquarePacking.WastedSpace.SharpWaste.Gap
