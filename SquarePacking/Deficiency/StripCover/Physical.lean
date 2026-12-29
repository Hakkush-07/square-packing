module

public import SquarePacking.Deficiency.StripCover.Price
public import SquarePacking.Deficiency.StripCover.Transfer
public import SquarePacking.Deficiency.StripCover.Witness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Relating the tile array to the squares on a physical block

The representative entry phase v and preliminary travel b are shared
between the face calculation and the observed tiles. Only these data,
not the choice of an ordered split, enter the hypotheses below.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripCover

namespace Layout

variable {k n N a h : ℕ} {P : Packing (Fin n) k k} {D : Layout k N}

/-- A column assignment for the part of the physical board on which we
read the conclusion. Array rows can extend beyond this block. -/
structure Matches (D : Layout k N) (P : Packing (Fin n) k k) (a h : ℕ)
    (col : Fin n → ℕ) (τ r : ℕ → ℝ) : Prop where
  index : ∀ i ∈ stripTiles P a h, col i < k
  small : ∀ j < k, τ j ≤ 1 / 16
  nn : ∀ j < k, 0 ≤ τ j + r j
  cap : ∀ i ∈ stripTiles P a h, (P.tile i).inclination ≤ τ (col i)
  fit : ∀ i ∈ stripTiles P a h,
    abs ((P.tile i).inclination - |D.F.b (col i + 1)|) ≤ D.d (col i)
  margin : ∀ i ∈ stripTiles P a h,
    |(P.tile i).center.1 - (col i + 1 / 2 : ℝ)| + τ (col i) / 2 ≤ D.m
  phase : ∀ i ∈ stripTiles P a h, ∃ z : ℤ,
    |(P.tile i).center.2 - 1 / 2 - (D.F.v (col i + 1) + z)| ≤ r (col i)

theorem Matches.alignment {col : Fin n → ℕ} {τ r : ℕ → ℝ}
    (M : D.Matches P a h col τ r) (W : Window N) :
    Alignment P (D.arc W) a h col τ (D.err W) r D.m where
  index := M.index
  center i hi := by
    have nn := (P.tile i).inclination_nonneg.trans (M.cap i hi)
    have b := M.margin i hi
    have e := abs_le.mp (show |(P.tile i).center.1 - (col i + 1 / 2 : ℝ)| ≤ 1 / 4 by
      linarith [D.small])
    exact ⟨by linarith [e.1], by linarith [e.2]⟩
  small := M.small
  nonneg _ := D.err_nn W
  cap := M.cap
  fit i hi := sub_le_iff_le_add'.mp
    (abs_le.mp (D.angle_fit W (M.index i hi) (M.fit i hi))).2
  margin := M.margin
  estimate i hi := by
    have b := (abs_le.mp (D.angle_fit W (M.index i hi) (M.fit i hi))).1
    linarith only [b]
  phase := M.phase

/-- The numerical tests on a block. All are in the initial parameters.
The parameter p is the desired lower bound on the clipped peak, γ the
relative error for the two missed cuts and H the maximum row weight. -/
structure Budget (D : Layout k N) (P : Packing (Fin n) k k) (a h : ℕ)
    (τ : ℕ → ℝ) (W : Window N) (c₀ E H p t κ γ : ℝ) : Prop where
  height : ∀ x, W.weight x ≤ H
  positive : 0 < h
  inside : a + h ≤ k
  cost : holeArea P (rows a h) + 3 * (h + 4) *
    (∑ j ∈ Finset.Ico 0 k, (τ j ^ 2 + 2 * D.err W j)) ≤ h / 8
  nt : 0 ≤ t
  tp : t ≤ p
  pp : 0 < p
  scale : p * E ^ (5 / 3 : ℝ) ≤ c₀
  nk : 0 ≤ κ
  sk : κ < 1
  absorb : 6 * (W.rate * D.B) ≤ κ * t
  ng : 0 ≤ γ
  loss : D.excess W H κ + H * D.B * D.changes W + t * Real.sqrt (k * D.squares W) ≤ γ * p

theorem margin_nn (D : Layout k N) : 0 ≤ D.m :=
  (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans
    (D.exit 0 (Nat.zero_le _) 0 (Nat.zero_le _)).close

theorem Budget.split_cost {τ : ℕ → ℝ} {W : Window N} {c₀ E H p t κ γ : ℝ}
    (b : D.Budget P a h τ W c₀ E H p t κ γ) :
    D.excess W H κ + H * D.B * Ordered.travelError (D.arc W) k +
      t * Real.sqrt (k * Ordered.energy (D.arc W) k) ≤ γ * p := by
  have nh := (W.positive 0).trans (b.height 0)
  exact le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (D.travel W)
    (mul_nonneg nh D.nn))) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (D.energy_bound W) (Nat.cast_nonneg _))) b.nt)) b.loss

end Layout

end SquarePacking.Deficiency.StripCover
