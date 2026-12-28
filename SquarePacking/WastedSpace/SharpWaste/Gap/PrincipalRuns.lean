module

public import SquarePacking.WastedSpace.SharpWaste.Gap.MeshRuns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two high intervals in both directions on the same board
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real Spans.Joint FourAngles

/-- The two-interval conclusion (5) for near-sharp three-orientation
packings. For each tolerance ε the loss is at most ε x^24 in sample
labels and ε x^12 in time on each retained leaf. Both spans use the
actual high indicator and both profile readings, with a buffer of
B x^12 and the signed clock on the same cuts. -/
theorem principal_runs {r B ε : ℝ} (hr : 0 < r) (hu : r < 1) (pB : 0 < B) (pe : 0 < ε) :
    ∃ σ ∈ Ioc 0 ε, ∃ q ∈ Ioc 0 ε, ∃ η ∈ Ioc 0 (ε / 18), ∃ τ ∈ Ioc 0 ε,
      ∀ᶠ k : ℕ in atTop,
      let L := (k : ℝ) + r
      let x := rootScale L
      let a := optimizer r
      ∀ {n : ℕ} (P : Packing (Fin n) L L), P.UsesAtMost 3 →
        P.waste ≤ (coefficientAt r + σ) * L ^ (3 / 5 : ℝ) →
        ∃ δ p σ' e : ℝ, ∃ positive : Bool, 0 < δ ∧ δ ≤ slopeCutoffAngle ∧
          0 < p ∧ σ' ∈ Ioc 0 e ∧ e ∈ Ioc 0 ε ∧ ClockBoard P δ p x a r q B σ' e positive ∧
          ∃ h ∈ Ioc 0 (x ^ 12), ∃ y l u z i j,
            ClockSection P δ p x a r σ' B h e positive .vertical y l u ∧
            ClockSection P δ p x a r σ' B h e positive .horizontal z i j ∧
            (z + L / 8 ≤ l ∨ u + L / 8 ≤ z) ∧
            PrincipalRuns P δ p x q (2 * (1 - r) / a ^ 2) σ' B η τ y l u z i j := by
  let a := optimizer r
  let S := 2 * (1 - r) / a ^ 2
  have pa : 0 < a := optimizer_pos hu
  have ps : 0 < S := by unfold S; have := sub_pos.mpr hu; positivity
  obtain ⟨m,big⟩ := exists_nat_gt (max (1 / a) (10 * (S + 1) / (ε / 18)))
  obtain ⟨lo,hi⟩ := max_lt_iff.mp big
  have pm : 0 < (m : ℝ) := lt_trans (by positivity) lo
  have ma := ((div_lt_iff₀ pa).mp lo).le
  have len := (div_le_iff₀ pm).mpr ((div_lt_iff₀' (by positivity)).mp hi).le
  obtain ⟨σ,pos,q,pq,τ,pt,run⟩ := mesh_runs hr hu pB pe (by exact_mod_cast pm : 0 < m) ma
  refine ⟨σ,pos,q,pq,10 * (S + 1) / m,⟨by positivity,len⟩,τ,
    ⟨pt.1,pt.2.trans (div_le_self pe.le ma)⟩,?_⟩
  filter_upwards [run] with k board
  intro L x a' n P three low
  obtain ⟨δ,p,σ',e,sign,hp,cap,pp,cs,ce,clock,step,y,l,u,z,i,j,row,col,far,_,_,bands⟩ :=
    board P three low
  exact ⟨δ,p,σ',e,sign,hp,cap,pp,cs,ce,clock,x ^ 12 / (m * a),step,y,l,u,z,i,j,row,col,far,bands⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
