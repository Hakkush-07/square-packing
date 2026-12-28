module

public import SquarePacking.WastedSpace.SharpWaste.Gap.MeshDelay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting the retained whole blocks by their elapsed time -/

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

namespace NodeChain

variable {n N : ℕ} {X : Finset ℕ} (C : NodeChain (stepNodes n N X))

/-- One start in the compressed chain for every surviving grid block. -/
theorem whole_lower (sub : X ⊆ Finset.range n) (pn : 0 < N) :
    n - X.card ≤ C.wholeStarts.card := by
  have inc : Finset.range n \ X ⊆ C.wholeStarts.image (fun i => C.node i / N) := by
    intro u hu
    obtain ⟨bound,out⟩ := Finset.mem_sdiff.mp hu
    have step : N * u ∈ stepStarts n N X :=
      mem_starts.mpr ⟨u,Finset.mem_range.mp bound,out,0,pn,by rw [Nat.add_zero,Nat.mul_comm]⟩
    obtain ⟨i,hi,eq⟩ := C.onto _ (start_nodes _ step).1
    have mem : C.node i ∈ stepStarts n N X := eq.symm ▸ step
    have tick := (C.next hi (start_nodes _ mem).2).1
    have div : C.node i / N = u := by rw [eq,Nat.mul_div_cancel_left _ pn]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr tick,mem⟩,by rw [origin,div,eq]⟩,div⟩
  simpa only [Finset.card_sdiff_of_subset sub,Finset.card_range] using
    (Finset.card_le_card inc).trans Finset.card_image_le

theorem whole_brief (Y : Finset ℕ) :
    (C.wholeStarts.filter (fun i => C.node i / N ∈ Y)).card ≤ Y.card := by
  apply Finset.card_le_card_of_injOn (fun i => C.node i / N)
    (fun _ hi => (Finset.mem_filter.mp hi).2)
  intro i hi j hj eq
  have ai := Finset.mem_filter.mp (Finset.mem_filter.mp hi).1
  have aj := Finset.mem_filter.mp (Finset.mem_filter.mp hj).1
  apply C.strict.injOn (Finset.mem_range.mp (Finset.mem_filter.mp ai.1).1).le
    (Finset.mem_range.mp (Finset.mem_filter.mp aj.1).1).le
  exact ai.2.symm.trans ((congrArg (N * ·) eq).trans aj.2)

end NodeChain

namespace BandMesh

/-- Missing blocks have zero clock time. No estimate of their number
is needed when passing from the clock lower bound to the start count. -/
theorem whole_time (pk : 0 < stride) (pd : 0 < d) (pg : 0 < g) (len : b = g / (d : ℝ)) :
    let T := a / x ^ 12 * (S * x ^ 24)
    T - b ^ 3 * T ≤ b * Msh.nodes.wholeStarts.card ∧
      b * Msh.nodes.wholeStarts.card ≤ 2 * T := by
  intro T
  let C := Msh.nodes
  have frac : stride / ((stride * d : ℕ) : ℝ) = 1 / d := by push_cast; field_simp
  have total : (∑ i ∈ Msh.mesh.indices, (Msh.mesh.step i).duration) =
      ((Msh.blocks - Msh.missing.card : ℕ) : ℝ) * b := by
    rw [Msh.actual.1]
    have eq : ∀ i, (Msh.mesh.step i).duration =
        if i ∈ C.steps (stepStarts Msh.blocks g Msh.missing) then 1 / (d : ℝ) else 0 := by
      intro i
      exact if_congr (Msh.actual.2.1 i).2.2 frac rfl
    simp only [eq,← Finset.sum_filter]
    have same : (Finset.range C.m).filter
        (fun i => i ∈ C.steps (stepStarts Msh.blocks g Msh.missing)) =
          C.steps (stepStarts Msh.blocks g Msh.missing) := by
      ext i
      exact Finset.mem_filter.trans ⟨And.right,fun hi => ⟨(Finset.mem_filter.mp hi).1,hi⟩⟩
    change (∑ _ ∈ (Finset.range C.m).filter
      (fun i => i ∈ C.steps (stepStarts Msh.blocks g Msh.missing)), 1 / (d : ℝ)) = _
    rw [same,Finset.sum_const,C.blocks Msh.sub,nsmul_eq_mul,Nat.cast_mul,mul_assoc,
      ← mul_div_assoc,mul_one,← len]
  constructor
  · apply (Msh.mesh.clock.trans_eq total).trans
    rw [mul_comm]
    have pb : 0 < b := len.symm ▸ (by positivity : 0 < g / (d : ℝ))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (C.whole_lower Msh.sub pg)) pb.le
  apply le_trans _ Msh.count
  rw [frac,show b * (Msh.nodes.wholeStarts.card : ℝ) =
    ((C.wholeStarts.card * g : ℕ) : ℝ) * (1 / d) by
      rw [Nat.cast_mul,mul_assoc,← mul_div_assoc,mul_one,← len,mul_comm]]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr C.whole_count) (by positivity)


end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
