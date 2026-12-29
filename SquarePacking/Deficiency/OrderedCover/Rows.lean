module

public import SquarePacking.Deficiency.OrderedCover.Discard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single cut for all tests on each retained block of rows

The bound on the waste and the allowed exceptional fraction are fixed
first. The constants and the threshold are independent of the packing. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.OrderedCover

open Filter

open StripCover Ordered

/-- The two cutoff parameters, transverse coordinate, periodic test
and endpoints of a row or column interval, in that order. -/
abbrev Line := ℝ → ℝ → ℝ → (ℝ → ℝ) → ℕ → ℕ → ℝ

def Split (line : Line) (k : ℕ) (cost : ℝ → ℝ → ℝ) (y : ℝ) (j : ℕ) : Prop :=
  ∀ {δ ν : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → power (-48) k ≤ ν → ν ≤ δ →
  ∀ {f : ℝ → ℝ} {B K : ℝ}, Test f B K →
    (∫ z in (0 : ℝ)..1, f z) - cost B K ≤ min (line δ ν y f 0 j) (line δ ν y f j k)

def Covers (line : Line) (k : ℕ) (ε : ℝ) (cost : ℝ → ℝ → ℝ) : Prop :=
  ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (ε * k) ∧
    ∀ y ∈ Icc (0 : ℝ) k, y ∉ U → ∃ j ≤ k, Split line k cost y j

def Blocks (line : Line) (k : ℕ) (ε : ℝ) (cost : ℝ → ℝ → ℝ) : Prop :=
  ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (ε * k) ∧
    ∀ a : ℕ, (∃ y ∈ rows a (height k), y ∈ Icc (0 : ℝ) k ∧ y ∉ U) →
      ∃ j ≤ k, ∀ y ∈ rows a (height k), y ∉ U → Split line k cost y j

theorem Blocks.covers {line : Line} {k : ℕ} {ε : ℝ} {cost : ℝ → ℝ → ℝ}
    (h : Blocks line k ε cost) (large : 4 ≤ height k) : Covers line k ε cost := by
  obtain ⟨U, mu, size, good⟩ := h
  refine ⟨U, mu, size, ?_⟩
  intro y hy out
  have mem : y ∈ rows ⌊y⌋₊ (height k) := by
    refine ⟨Nat.floor_le hy.1, ?_⟩
    linarith only [Nat.lt_floor_add_one y, show (4 : ℝ) ≤ height k by exact_mod_cast large]
  obtain ⟨j, hj, split⟩ := good _ ⟨y, mem, hy, out⟩
  exact ⟨j, hj, split y mem out⟩

/-- One exceptional set and one cut per block. The split is chosen
before the two cutoffs, the test and even the height in that block. -/
theorem on_blocks {c ε : ℝ} (pc : 0 < c) (pε : 0 < ε) :
    ∃ D > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} (R : Packing (Fin n) k k),
      R.StrictlyCompressed → R.waste ≤ allowance c k →
        Blocks (rowTest R) k ε (loss D k) := by
  obtain ⟨C, A, lc, pa, make⟩ := StripFlow.most_blocks
  obtain ⟨c₀, F, pc₀, pf, cover⟩ := block_cover
  have pos := zero_lt_one.trans_le lc
  let P : Parameters := ⟨C, A, 2 * C * c / ε, c₀ / c ^ (5 / 3 : ℝ), lc, pa,
    by positivity, by positivity⟩
  have price : P.p₀ * c ^ (5 / 3 : ℝ) = c₀ := div_mul_cancel₀ _ (by positivity)
  have scale : P.M * ε = 2 * P.C * c := div_mul_cancel₀ _ pε.ne'
  obtain ⟨D, pd, bound⟩ := P.loss_bound
  refine ⟨D, pd, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ), P.ready, P.conditions pc price,
    P.discard pε pf scale, bound] with k hk ready ok discard bl
  intro n R hc hw
  obtain ⟨U, mu, su, arrays⟩ := make R (h := height k) (e := P.e k) (ζ := power (-120) k)
    ready.large (P.e_pos hk) ready.scale ready.short ready.small (power_pos _ hk)
    ready.width ready.room
  obtain ⟨V, mv, sv, use⟩ := cover R hc hw (power_pos (-1) hk)
  have nw := R.waste_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine ⟨U ∪ V, mu.union mv, discard nw hw su sv, ?_⟩
  rintro a ⟨y, hy, board, out⟩
  obtain ⟨inside, holes, L, τ, r, fit, m, col, bounds⟩ :=
    arrays a ⟨y, hy, board, fun h => out (Or.inl h)⟩
  have ph : 0 < height k := lt_of_lt_of_le (by decide) ready.large
  have b := tent_controls (D := P.totals k) ph ok.weight bounds m col
  obtain ⟨j, hj, split⟩ := use fit (b.budget ph ok inside holes)
  refine ⟨j, hj, ?_⟩
  intro z hz good δ ν pδ sδ pv sv f B K test
  have tilt : (P.totals k).H * L.B ≤ ν := by rw [b.columns]; exact ready.tilt.trans pv
  have le := split z hz (fun h => good (Or.inr h)) pδ sδ tilt sv test
  refine le_trans (sub_le_sub_left ?_ _) le
  exact (b.loss test.bound_nonneg test.slope_nonneg _ _).trans
    (bl test.bound_nonneg test.slope_nonneg)

end SquarePacking.Deficiency.OrderedCover
