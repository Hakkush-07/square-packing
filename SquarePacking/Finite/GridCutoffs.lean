module

public import SquarePacking.Finite.UniformGap
public import SquarePacking.Finite.Goebel.FixedTilt
public import SquarePacking.Finite.Goebel.FixedFraction
public import SquarePacking.Finite.Goebel.StackCutoff
import Mathlib.Tactic.Linarith

/-! # How soon a prescribed excess fits

For floor(αk) extra squares the onset at tolerance Δ has order Δ^(-5/2)
with unrestricted orientations and Δ^(-3) with two. The latter order
is unchanged if a single pair must work for the whole tail.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.GridCutoffs

open Real Filter CompressionAngles Staircase

/-- Each board can use its own packing at the given orientation budget. -/
def belowFrom (f : ℕ → ℝ) (α Δ : ℝ) (K : ℕ) : Prop :=
  ∀ k : ℕ, K ≤ k → f (k ^ 2 + ⌊α * k⌋₊) < k + α / 2 + Δ

/-- The same tilt must work on every board. The side can vary. -/
def commonFrom (α Δ : ℝ) (K : ℕ) : Prop :=
  ∃ θ : ℝ, ∀ k : ℕ, K ≤ k → ∃ L : ℝ, 0 ≤ L ∧ L < k + α / 2 + Δ ∧
    Fits {0, θ} (box L L) (↑(k ^ 2 + ⌊α * k⌋₊ : ℕ) : ℝ)

private theorem rounding {α p c L : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (large : 1 / c ≤ (k : ℝ) ^ (1 - p)) (hc : 0 < c)
    (gap : c / (k : ℝ) ^ p ≤ L - (k + ⌊α * k⌋₊ / (2 * (k : ℝ)))) :
    c / 2 / (k : ℝ) ^ p ≤ L - (k + α / 2) := by
  have kp : 0 < (k : ℝ) := by positivity
  rw [rpow_sub kp, rpow_one, div_le_div_iff₀ hc (by positivity), one_mul] at large
  have err : 1 / (2 * (k : ℝ)) ≤ c / 2 / (k : ℝ) ^ p := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have loss : α / 2 - ⌊α * k⌋₊ / (2 * (k : ℝ)) ≤ 1 / (2 * (k : ℝ)) := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
    linarith only [Nat.lt_floor_add_one (α * k)]
  rw [div_right_comm] at err ⊢
  linarith only [err, loss, gap]

private theorem proportional {α : ℝ} (ha : 0 < α) (ha' : α < 2) :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      let n := k ^ 2 + ⌊α * k⌋₊
      let y := k + α / 2
      c / (k : ℝ) ^ (2 / 5 : ℝ) ≤ minimumSide n - y ∧
      c / (k : ℝ) ^ (1 / 3 : ℝ) ≤ side 2 n - y ∧
      side 3 n - y ≤ 1000 / (k : ℝ) ^ (2 / 5 : ℝ) := by
  obtain ⟨c, hc, gap⟩ := uniform_gap (sub_pos.mpr ha') (by linarith : 2 - α < 2)
  have grow (p : ℝ) (hp : p < 1) :=
    ((tendsto_rpow_atTop (sub_pos.mpr hp)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (1 / c)
  refine ⟨c / 2, half_pos hc, ?_⟩
  filter_upwards [gap, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / α),
    grow (2/5) (by norm_num), grow (1/3) (by norm_num)] with k g hk big free two
  intro n y
  have one : 1 ≤ ⌊α * k⌋₊ := Nat.le_floor (by simpa using (div_le_iff₀' ha).mp big)
  have floor := Nat.floor_le (show 0 ≤ α * (k : ℝ) by positivity)
  obtain ⟨root, lo, _, hi, low, _⟩ := g _ one (by simpa using floor)
  refine ⟨rounding hk free hc lo, rounding hk two hc low, ?_⟩
  have le : (⌊α * k⌋₊ : ℝ) / (2 * (k : ℝ)) ≤ α / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [floor]
  exact le_trans (sub_le_sub le_rfl (root.trans (add_le_add_right le _))) hi

private theorem necessary {α Δ c p : ℝ} {N K : ℕ} {f : ℕ → ℝ}
    (hp' : p ≤ 1) (hn : 1 ≤ N) (hd : 0 < Δ) (small : Δ * N < c)
    (lo : ∀ k : ℕ, N ≤ k →
      c / (k : ℝ) ^ p ≤ f (k ^ 2 + ⌊α * k⌋₊) - (k + α / 2))
    (pack : belowFrom f α Δ K) : c ≤ Δ * (K : ℝ) ^ p := by
  have test (k : ℕ) (nk : N ≤ k) (kk : K ≤ k) : c < Δ * (k : ℝ) ^ p := by
    have hk := hn.trans nk
    exact (div_lt_iff₀ (by positivity)).mp ((lo k nk).trans_lt
      (by linarith only [pack k kk]))
  rcases le_total N K with le | le
  · exact (test K le le_rfl).le
  · exact False.elim ((test N le_rfl le).not_ge
      ((mul_le_mul_of_nonneg_left (rpow_le_self_of_one_le (by exact_mod_cast hn) hp') hd.le).trans
        small.le))

/-- Necessary and sufficient scales for a starting grid K. The sufficient
unrestricted bound uses only three angles. A common pair attains the
two-orientation scale with leading coefficient 27(1-α/2)/2. -/
theorem cutoff_bounds {α : ℝ} (ha : 0 < α) (ha' : α < 2) :
    ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ Δ : ℝ, 0 < Δ → Δ < δ → ∀ K : ℕ,
      (belowFrom minimumSide α Δ K → c ≤ Δ * (K : ℝ) ^ (2 / 5 : ℝ)) ∧
      (1000 < Δ * (K : ℝ) ^ (2 / 5 : ℝ) → belowFrom (side 3) α Δ K) ∧
      (belowFrom (side 2) α Δ K → c ≤ Δ * (K : ℝ) ^ (1 / 3 : ℝ)) ∧
      (commonFrom α Δ K → belowFrom (side 2) α Δ K) ∧
      (⌈27 * (1 - α / 2) / (2 * Δ ^ 3) - α / 2⌉₊ ≤ K → commonFrom α Δ K) := by
  obtain ⟨c, hc, all⟩ := proportional ha ha'
  obtain ⟨N, start⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and all)
  have hn := (start N le_rfl).1
  have np : 0 < (N : ℝ) := by positivity
  refine ⟨c, hc, min (min c 1000 / N) (1 - α / 2), lt_min (by positivity) (by linarith), ?_⟩
  intro Δ hd small K
  obtain ⟨lt, room⟩ := lt_min_iff.mp small
  obtain ⟨tiny, cap⟩ := lt_min_iff.mp ((lt_div_iff₀ np).mp lt)
  have test := necessary (α := α) (K := K) (f := minimumSide)
    (by norm_num : (2 / 5 : ℝ) ≤ 1) hn hd tiny
    (fun k hk => (start k hk).2.1)
  refine ⟨test, ?_, necessary (by norm_num) hn hd tiny
    (fun k hk => (start k hk).2.2.1), ?_, ?_⟩
  · intro big k hk
    have le : N ≤ K := by
      by_contra! bad
      have b := rpow_le_rpow (Nat.cast_nonneg K) (Nat.cast_le.mpr bad.le)
        (by norm_num : (0 : ℝ) ≤ 2 / 5)
      exact big.not_ge ((mul_le_mul_of_nonneg_left (b.trans
        (rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num))) hd.le).trans
          cap.le)
    have kp := hn.trans (le.trans hk)
    have l := big.trans_le (mul_le_mul_of_nonneg_left (rpow_le_rpow
      (Nat.cast_nonneg K) (Nat.cast_le.mpr hk) (by norm_num)) hd.le)
    exact sub_lt_iff_lt_add'.mp ((start k (le.trans hk)).2.2.2.trans_lt
      ((div_lt_iff₀ (by positivity)).mpr l))
  · rintro ⟨θ, fit⟩ k hk
    obtain ⟨L, hl, bound, pack⟩ := fit k hk
    exact (Goebel.fit_side hl pack).trans_lt bound
  · intro lo
    obtain ⟨hp, short, _, _, _, _, _, fit⟩ := Goebel.Bands.fixed_tilt ha hd (by linarith)
    refine ⟨_, fun k hk => ⟨_, ?_, ?_, fit k (lo.trans hk)⟩⟩
    · exact add_nonneg (Nat.cast_nonneg _) (by linarith)
    · linarith only [short]

open Goebel.Bands

/-- A rectangular upright core and two bands containing only parallel stacks.
The angle, core dimensions, stack heights, spacings and offset may all vary. -/
def stacksFrom (α Δ : ℝ) (K : ℕ) : Prop :=
  ∀ k : ℕ, K ≤ k → ∃ (a b : ℕ) (c s h : ℝ)
    (A : StackLayout (k + h) (k + h - b) c s) (B : StackLayout b (k + h - a) c s),
    0 < c ∧ 0 < s ∧ s ≤ c ∧ c ^ 2 + s ^ 2 = 1 ∧ 0 ≤ h ∧ h < α / 2 + Δ ∧
    (k : ℝ) ^ 2 + ⌊α * k⌋₊ ≤
      (a : ℝ) * b + (∑ i, (A.height i : ℝ)) + ∑ i, (B.height i : ℝ)

/-- For the parallel-stack model the leading coefficient of the explicit
fixed-tilt bound is necessary, even with separate tilts for different k. -/
theorem stacksFrom_lower {α Δ : ℝ} {K : ℕ} (hd : 0 < Δ) (left : 64 * Δ ≤ α / 2)
    (right : 64 * Δ ≤ 1 - α / 2) (pack : stacksFrom α Δ K) :
    ⌈27 * (1 - α / 2 - 2 * Δ) / (2 * Δ ^ 3)⌉₊ ≤ K := by
  have test (k : ℕ) (hk : K ≤ k) (large : 1 ≤ (k : ℝ) * Δ) :
      27 * (1 - α / 2 - 2 * Δ) ≤ 2 * k * Δ ^ 3 := by
    obtain ⟨a, b, c, s, h, A, B, cp, sp, sc, unit, hp, hi, count⟩ := pack k hk
    obtain ⟨U, au⟩ := A.le_capacity cp sp unit
    obtain ⟨V, bv⟩ := B.le_capacity cp sp unit
    apply stack_cutoff_lower U V cp sp sc unit hd left right large hp hi.le
    rw [show 2 * (α / 2) = α by ring]
    exact count.trans (add_le_add (add_le_add le_rfl au) bv)
  apply Nat.ceil_le.mpr
  rw [div_le_iff₀ (by positivity)]
  rcases le_or_gt 1 ((K : ℝ) * Δ) with large | small
  · linarith only [test K le_rfl large]
  let n := ⌈1 / Δ⌉₊
  have ge : 1 ≤ (n : ℝ) * Δ := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have kn : K ≤ n := by
    exact_mod_cast (le_of_mul_le_mul_right (small.le.trans ge) hd)
  have hi : (n : ℝ) * Δ < 1 + Δ := by
    have lt : (n : ℝ) < 1 / Δ + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [mul_lt_mul_of_pos_right lt hd, div_mul_cancel₀ (1 : ℝ) hd.ne']
  have dl : Δ ≤ 1 := by linarith
  have cost := mul_le_mul_of_nonneg_right (show (n : ℝ) * Δ ≤ 2 by linarith) (sq_nonneg Δ)
  exfalso
  linarith only [test n kn ge, cost, mul_le_of_le_one_right hd.le dl, right, hd]

end SquarePacking.WastedSpace.GridCutoffs
