module

public import SquarePacking.WastedSpace.TailProfiles.Diagonal
public import SquarePacking.WastedSpace.TailProfiles.Necessity
public import SquarePacking.WastedSpace.TailProfiles.Supports
import Mathlib.Tactic.Linarith

/-! # A criterion for limiting tilt profiles -/

@[expose] public section
noncomputable section

open Filter

namespace SquarePacking.WastedSpace.TailProfiles

open Tails Real Topology

def Occurs (c : ℝ → ℝ) :=
  ∃ (C : ℝ) (n : ℝ → ℕ) (P : ∀ L, Packing (Fin (n L)) L L),
    1 ≤ C ∧ (∀ᶠ L in atTop, (P L).waste ≤ C * cost L) ∧
      ∀ b ∈ Domain, liminf (fun L => ratio (P L) b) atTop = c b

/-- Realize the prescribed lower limits using the stronger construction of ordinary limits. -/
theorem occurs {c : ℝ → ℝ} (p : Profile c) (sum : Summable fun b => √(c b)) :
    Occurs c := by
  let K := ∑' b, √(c b)
  have bd : Budget c K := fun S => sum.sum_le_tsum S (fun _ _ => sqrt_nonneg _)
  obtain ⟨n, P, hw, lim⟩ :=
    realize p bd (g := fun L => ⌊L⌋₊) (Or.inl tendsto_nat_floor_atTop)
  have one : 1 ≤ wasteFactor K := by
    unfold wasteFactor
    linarith only [allowance_pos bd.nonneg]
  exact ⟨_, n, P, one, hw.mono fun _ h => h.1, fun b hb => (lim b hb).liminf_eq⟩

/-- Theorem 2 holds uniformly in the packing and the finite set of thresholds. -/
theorem separated_tails : ∃ K ≥ (0 : ℝ), TailBound K := by
  obtain ⟨A, ha, h⟩ := localize
  exact ⟨_, by positivity, tail_bound ha h⟩

/-- The same constant controls every family of sides tending to infinity. -/
theorem liminf_budget :
    ∃ K ≥ (0 : ℝ), ∀ {ι : Type*} [Preorder ι] [NeBot (atTop : Filter ι)]
      {l : ι → ℝ} {m : ι → ℕ} (P : ∀ i, Packing (Fin (m i)) (l i) (l i)),
      Tendsto l atTop atTop → ∀ {C : ℝ}, (∀ᶠ i in atTop, (P i).waste ≤ C * cost (l i)) →
      ∀ {c : ℝ → ℝ}, Profile c →
      (∀ b ∈ Domain, c b ≤ liminf (fun i => ratio (P i) b) atTop) → Budget c (K * max 1 C) := by
  obtain ⟨K, hk, bound⟩ := separated_tails
  refine ⟨K, hk, ?_⟩
  intro ι _ _ l m P large C hw c p lo
  refine necessary P large bound hk (le_max_left ..) ?_ p lo
  filter_upwards [hw, large.eventually (eventually_gt_atTop 0)] with i hi hl
  exact hi.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (cost_pos hl).le)

/-- A profile is attainable exactly when its square roots are summable. -/
theorem criterion {c : ℝ → ℝ} (p : Profile c) :
    Occurs c ↔ Summable fun b => √(c b) := by
  refine ⟨?_, occurs p⟩
  rintro ⟨C, n, P, _, hw, eq⟩
  obtain ⟨_, _, bound⟩ := liminf_budget.{0}
  exact (bound P tendsto_id hw p
    (fun b hb => (eq b hb).ge)).summable

end SquarePacking.WastedSpace.TailProfiles
