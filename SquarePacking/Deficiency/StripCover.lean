module

public import SquarePacking.Deficiency.StripCover.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Ordered covering on a block of rows

The local hypotheses are tile positions and inclinations (Layout and
Layout.Matches) and numerical bounds on their errors (Layout.Budget).
The peak, the total price and the transfer to physical rows are deduced.
Constructing suitable layouts on most of a compressed board is separate.

The face comparison follows the same height label through all columns.
It uses neither an area estimate for trimmed gaps nor a smooth test of
the horizontal phase. The phase tested in the conclusion is vertical.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripCover

open Ordered

def Layout.loss {k N : ℕ} (D : Layout k N) (W : Window N) (τ r : ℕ → ℝ)
    (H γ η B K : ℝ) :=
  B * (2 * γ + H * D.B + 2 * D.changes W) + K * D.squares W / 2 +
    transferLoss (D.arc W) k τ (D.err W) r D.m η B K

def rowTest {k n : ℕ} (P : Packing (Fin n) k k) (δ ν y : ℝ) (f : ℝ → ℝ) (l u : ℕ) :=
  ∫ x in (l : ℝ)..u, lowTilt P δ ν y x * f (rowLift P y x)

/-- The finite form of (O1) on every block meeting the local hypotheses.
The exceptional set is chosen globally. Each eligible block has a
single cut for all retained heights, tilt cutoffs and periodic tests. -/
theorem block_cover :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧
    ∀ {n k : ℕ} {E η : ℝ} (P : Packing (Fin n) k k),
      P.StrictlyCompressed → P.waste ≤ E → 0 < η →
      ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (C * P.waste / η) ∧
      ∀ {a h N : ℕ} {D : Layout k N} {W : Window N} {col : Fin n → ℕ}
        {τ r : ℕ → ℝ} {H p t κ γ : ℝ},
        D.Matches P a h col τ r → D.Budget P a h τ W c₀ E H p t κ γ →
        ∃ j ≤ k, ∀ y ∈ rows a h, y ∉ U →
          ∀ {δ ν : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → H * D.B ≤ ν → ν ≤ δ →
          ∀ {f : ℝ → ℝ} {B K : ℝ}, Test f B K →
            (∫ z in (0 : ℝ)..1, f z) - D.loss W τ r H γ η B K ≤
              min (rowTest P δ ν y f 0 j) (rowTest P δ ν y f j k) := by
  obtain ⟨c₀, pc, peak⟩ := clipped_peak
  obtain ⟨C, pos, cut⟩ := good_rows
  refine ⟨c₀, C, pc, pos, ?_⟩
  intro n k E η P hc he ph
  obtain ⟨U, mu, size, good⟩ := cut P ph
  refine ⟨U, mu, size, ?_⟩
  intro a h N D W col τ r H p t κ γ M b
  have A := M.alignment W
  have witness := peak hc b.positive b.inside he A.toColumns b.cost b.nt b.tp b.pp b.scale
  have cost := D.price W b.height b.nt b.nk b.sk b.absorb
  obtain ⟨j, jk, split⟩ := ordered_cover (D.zero W).1 (D.zero W).2 b.nt
    (fun _ hi => D.max_tilt W b.height hi) b.pp witness cost b.ng b.split_cost
  refine ⟨j, jk, ?_⟩
  intro y hy out δ ν pd sd cap vd f B K test
  obtain ⟨Z, row⟩ := good y out
  have nv := (mul_nonneg ((W.positive 0).trans (b.height 0)) D.nn).trans cap
  have transfer {l u : ℕ} (lu : l ≤ u) (uk : u ≤ k) :
      sample (D.arc W) (Finset.Ico l u) f ≤
        transferLoss (D.arc W) k τ (D.err W) r D.m η B K + rowTest P δ ν y f l u :=
    A.transfer row hy b.inside D.margin_nn (D.small.trans (by norm_num)) pd sd nv vd
      (fun _ hi => (D.max_tilt W b.height hi).trans cap) M.nn lu uk test
  obtain ⟨left, right⟩ := le_min_iff.mp (split f B K test)
  have energy_le := mul_le_mul_of_nonneg_left (D.energy_bound W) test.slope_nonneg
  have travel_le : B * travelError (D.arc W) k ≤ B * D.changes W :=
    mul_le_mul_of_nonneg_left (D.travel W) test.bound_nonneg
  unfold Layout.loss
  exact le_min (by linarith only [left.trans (transfer (Nat.zero_le _) jk), energy_le, travel_le])
    (by linarith only [right.trans (transfer jk le_rfl), energy_le, travel_le])

end SquarePacking.Deficiency.StripCover
