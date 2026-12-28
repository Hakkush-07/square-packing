module

public import SquarePacking.WastedSpace.SharpWaste.Gap.GridReady
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Cover and edge budget for the measured chain, including gaps -/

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


variable {β radius err W pad width : ℝ} {k' N' : ℕ} {j : ℕ → ℕ} {U : Set ℝ}

theorem selected_count (pk : 0 < stride) (pd : 0 < d) (strict : StrictMonoOn j (Iic N'))
    (last : j N' ≤ Msh.nodes.m) :
    N' * (1 / (d : ℝ)) ≤ 2 * (a / x ^ 12 * (S * x ^ 24)) := by
  have large (i) (hi : i ≤ N') : i ≤ j i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      exact Nat.succ_le_of_lt ((ih (Nat.le_of_succ_le hi)).trans_lt
        (strict (Nat.le_of_succ_le hi) hi (Nat.lt_succ_self _)))
  have eq : (stride : ℝ) / ((stride * d : ℕ) : ℝ) = 1 / d := by push_cast; field_simp
  have cnt := Msh.count
  rw [eq] at cnt
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((large _ le_rfl).trans last))
    (by positivity)).trans cnt

/-- The cover is for the *entire* interval between the two margins.
The starting windows can therefore be chosen afterwards. -/
theorem grid_paths (ready : Ready P δ x p a S η τ radius err W pad d k')
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (eq : |β| = p)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β)
    (pk : 0 < stride) (pd : 0 < d) (hy : y ∈ Icc 0 L) (board : Icc 0 L ⊆ Icc s r)
    (test : ∀ z, ok z → FlightTest (f true).flow (f false).flow r y (radius * x ^ 12)
      (1 / x ^ 2) (x ^ 11) width U z)
    (step : |stride * v| = x ^ 12 / (d * a)) (band : u - l ≤ (S + 1) * x ^ 24)
    (order : Monotone j) (strict : StrictMonoOn j (Iic N')) (last : j N' ≤ Msh.nodes.m) :
    let G := (f false).flow
    let c := Msh.labelsAt ∘ j
    let A := velocity a x
    FlightCover (f true).flow G L β (4 * ((k' : ℝ) + 1)) (Finset.range N') c
      (fun i => c (i + 1)) (fun i => Interior G L A pad (c i) (c (i + 1))) ∧
    ∀ q ∈ Icc 0 L, (∑ i ∈ Finset.range N', edge G A pad (c i) (c (i + 1)) q) ≤
      err * x ^ 24 := by
  intro G c A'
  have hp := (shape.1.trans_le shape.2.1).trans_le shape.single.1
  have pair := matched_transverse f hl hp hs false
  have tilt : 4 * |β| ≤ A' := by rw [eq]; exact ready.tilt
  have slow (z) : |TransportDirection.vertical.sectionVelocity
      (capVelocity P.pinwheelCompletion δ) z| ≤ A' := by
    simpa only [TransportDirection.sectionVelocity,abs_neg] using
      (shape.slow hl hs δ (.inl rfl) z).trans tilt
  have scale := ready.size
  rw [← step] at scale
  have fit := Msh.grid_fit pair hy board slow test scale band order strict last
  refine ⟨fit.cover pair tilt slow (fun _ _ => measurableSet_Icc) (fun _ _ => Subset.rfl),?_⟩
  intro q hq
  exact (Msh.grid_edges hy scale.speed slow order hq pad N').trans
    (ready.edges _ _ band (Msh.selected_count pk pd strict last))

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
