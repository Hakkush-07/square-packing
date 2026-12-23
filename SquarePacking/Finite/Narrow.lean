module

public import SquarePacking.Finite.Narrow.Parity
public import SquarePacking.Finite.Narrow.Construction
public import SquarePacking.Finite.Narrow.Minimum
import SquarePacking.Finite.TileBounds
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith

/-! # Exact height of a narrow rectangle

With k = n − 2, the test uses a single slope x in (0,1]. For odd n only
x = 1 is needed. The lower bound uses the three inequalities in LocalBounds.
The constructions do not require these inputs. -/

@[expose] public section
noncomputable section

namespace SquarePacking.Narrow

open Real

variable {k : ℕ} {W H : ℝ}

theorem one_iff (lo : 1 ≤ W) : Nonempty (Packing (Fin 1) W H) ↔ 1 ≤ H := by
  refine ⟨fun ⟨P⟩ => ?_, fun room => straight lo (by simpa using room)⟩
  obtain ⟨l, u⟩ := (Finite.center_range (P.contained 0)).2
  linarith

theorem fits_iff (h : LocalBounds) (lo : 1 ≤ W) (hi : W < 2) :
    Nonempty (Packing (Fin (k + 2)) W H) ↔ Admissible k W H := by
  refine ⟨fun ⟨P⟩ => lower h lo hi P, fun test => ?_⟩
  cases k with
  | succ k => exact upper (Nat.succ_pos k) lo hi.le test
  | zero =>
    apply straight lo
    rcases test with room | ⟨x, hx, _, _, room⟩
    · simpa using room
    simp only [height, Nat.cast_zero, zero_mul, add_zero] at room
    norm_num
    linarith [mul_pos (show 0 < alpha W by unfold alpha; linarith) hx]

theorem two_iff (h : LocalBounds) (lo : 1 ≤ W) (hi : W < 2) :
    Nonempty (Packing (Fin 2) W H) ↔ 2 ≤ H := by
  refine ⟨fun ⟨P⟩ => ?_, fun room => straight lo (by simpa using room)⟩
  obtain ⟨m, θ, bound⟩ := walk (k := 0) P hi
  simp only [total, Finset.range_zero, Finset.sum_empty, add_zero] at bound
  have a : 0 ≤ alpha W := by unfold alpha; linarith
  linarith only [bound, h.endTile W (m 0) (θ 0), end_right h W (m 0) (θ 1),
    mul_nonneg a (abs_nonneg (m 0))]

theorem odd_iff (h : LocalBounds) (odd : Odd k) (lo : 1 ≤ W) (hi : W < 2) :
    Nonempty (Packing (Fin (k + 2)) W H) ↔ min ((k : ℝ) + 2) (zigzag k W) ≤ H := by
  rw [fits_iff h lo hi, min_le_iff]
  refine or_congr_right ⟨?_, fun room =>
    ⟨1, one_pos, le_rfl, fun _ => rfl, (height_one k W).le.trans room⟩⟩
  rintro ⟨x, _, _, eq, room⟩
  rwa [eq odd, height_one] at room

theorem even_iff (h : LocalBounds) (even : Even k) (lo : 1 ≤ W) (hi : W < 2) :
    Nonempty (Packing (Fin (k + 2)) W H) ↔
      (k : ℝ) + 2 ≤ H ∨ ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ height k W x ≤ H := by
  rw [fits_iff h lo hi]
  simp [Admissible, Nat.not_odd_iff_even.mpr even]

/-- One slope works for all proposed heights at the given width. -/
theorem even_minimum (h : LocalBounds) (hk : 1 ≤ k) (even : Even k) (lo : 1 ≤ W) (hi : W < 2) :
    ∃! x : ℝ, x ∈ Set.Ioo 0 1 ∧ IsMinOn (height k W) (Set.Ioc 0 1) x ∧
      ∀ H : ℝ, Nonempty (Packing (Fin (k + 2)) W H) ↔
        min ((k : ℝ) + 2) (height k W x) ≤ H := by
  obtain ⟨x, ⟨hx, opt⟩, unique⟩ := minimizing_slope hk hi
  refine ⟨x, ⟨hx, opt, fun H => ?_⟩, fun y hy => unique y ⟨hy.1, hy.2.1⟩⟩
  rw [even_iff h even lo hi, min_le_iff]
  refine or_congr_right ⟨?_, fun room => ⟨x, hx.1, hx.2.le, room⟩⟩
  rintro ⟨y, p, q, room⟩
  exact (opt (show y ∈ Set.Ioc (0 : ℝ) 1 from ⟨p, q⟩)).trans room

/-- Width where the alternating layout at slope x ties the upright stack. -/
def criticalWidth (k : ℕ) (x : ℝ) : ℝ :=
  2 * (2 * x + k * (√(span x ^ 2 + 2 * span x) - 1)) / (2 * x + k * span x)

theorem strict_iff (h : LocalBounds) (lo : 1 ≤ W) (hi : W < 2) :
    (∃ H : ℝ, H < (k : ℝ) + 2 ∧ Nonempty (Packing (Fin (k + 2)) W H)) ↔
      ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ (Odd k → x = 1) ∧ criticalWidth k x < W := by
  have test (x : ℝ) (hx : 0 < x) : criticalWidth k x < W ↔ height k W x < (k : ℝ) + 2 := by
    have hp : 0 < span x := by unfold span; positivity
    rw [criticalWidth, div_lt_iff₀ (by positivity)]
    unfold height step alpha
    constructor <;> intro l <;> linarith only [l]
  simp_rw [fits_iff h lo hi]
  constructor
  · rintro ⟨H, lt, room | ⟨x, hx, hx', odd, room⟩⟩
    · exact (lt.not_ge room).elim
    exact ⟨x, hx, hx', odd, (test x hx).mpr (room.trans_lt lt)⟩
  rintro ⟨x, hx, hx', odd, lt⟩
  exact ⟨_, (test x hx).mp lt, .inr ⟨x, hx, hx', odd, le_rfl⟩⟩

theorem odd_threshold (h : LocalBounds) (odd : Odd k) (lo : 1 ≤ W) (hi : W < 2) :
    (∃ H : ℝ, H < (k : ℝ) + 2 ∧ Nonempty (Packing (Fin (k + 2)) W H)) ↔
      threshold k < W := by
  have eq := (threshold_spec (show 1 ≤ k from odd.pos)).2.2
  have pos : 0 < (k : ℝ) + 1 := by positivity
  simp_rw [odd_iff h odd lo hi]
  constructor
  · rintro ⟨H, lt, room⟩
    have ub := (min_le_iff.mp room).resolve_left lt.not_ge
    apply lt_of_mul_lt_mul_left _ pos.le
    unfold zigzag at eq ub
    linarith
  intro lt
  refine ⟨_, ?_, min_le_right _ _⟩
  unfold zigzag at eq ⊢
  linarith [mul_lt_mul_of_pos_left lt pos]

/-- Fitting in a strictly smaller closed rectangle is equivalent to fitting
in the open rectangle. This criterion excludes a second full column. -/
theorem open_two (h : LocalBounds) (L : ℝ) :
    (∃ W H : ℝ, 1 ≤ W ∧ W < 2 ∧ H < L ∧ Nonempty (Packing (Fin (k + 2)) W H)) ↔
      2 + k * (2 * √2 - 2) < L := by
  constructor
  · rintro ⟨W, H, lo, hi, lt, pack⟩
    apply lt_of_le_of_lt _ lt
    rcases (fits_iff h lo hi).mp pack with room | ⟨x, hx, hx', _, room⟩
    · have ub : 2 * √2 - 2 ≤ 1 := by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [mul_le_mul_of_nonneg_left ub (Nat.cast_nonneg (α := ℝ) k)]
    apply le_trans _ room
    have pa : 0 < alpha W := by unfold alpha; linarith
    have ub : 2 * √2 - 2 ≤ step W x := by
      linarith [step_bound hi.le hx hx', mul_nonneg pa.le (sq_nonneg (1 - x))]
    unfold height
    linarith [mul_pos pa hx, mul_le_mul_of_nonneg_left ub (Nat.cast_nonneg (α := ℝ) k)]
  intro room
  let ε := min 1 ((L - (2 + k * (2 * √2 - 2))) / (2 * (k + 1 : ℝ)))
  have p : 0 < ε := lt_min one_pos (div_pos (by linarith) (by positivity))
  have lo : 1 ≤ 2 - ε := by linarith [show ε ≤ 1 from min_le_left _ _]
  have hi : 2 - ε < 2 := by linarith
  refine ⟨_, _, lo, hi, ?_, (fits_iff h lo hi).mpr (.inr ⟨1, one_pos, le_rfl,
    fun _ => rfl, (height_one k _).le⟩)⟩
  have small : ε * (2 * (k + 1 : ℝ)) ≤ L - (2 + k * (2 * √2 - 2)) :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  unfold zigzag
  linarith only [room, small]

/-- Exact capacity of the open 2 by L rectangle at integral L ≥ 3. -/
theorem open_capacity (h : LocalBounds) {L : ℕ} (hL : 3 ≤ L) :
    (∃ W H : ℝ, 1 ≤ W ∧ W < 2 ∧ H < L ∧ Nonempty (Packing (Fin (k + 2)) W H)) ↔
      k + 2 ≤ 2 + ⌊((L : ℝ) - 2) * (1 + √2) / 2⌋₊ := by
  have lt : (2 : ℝ) < L := by exact_mod_cast hL
  have ir : Irrational (((L : ℝ) - 2) * (1 + √2) / 2) := by
    have pos : L - 2 ≠ 0 := by omega
    simpa [Nat.cast_sub (show 2 ≤ L by omega)] using
      ((irrational_sqrt_two.natCast_add 1).natCast_mul pos).div_natCast (by decide : (2 : ℕ) ≠ 0)
  rw [open_two h, Nat.add_comm 2, Nat.add_le_add_iff_right,
    Nat.le_floor_iff (by have := sub_pos.mpr lt; positivity),
    le_iff_lt_or_eq, or_iff_left (ir.ne_nat k).symm]
  have sq := sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have pos : 0 < (1 + √2) / 2 := by positivity
  rw [← mul_lt_mul_iff_left₀ pos]
  have e : (2 * √2 - 2) * ((1 + √2) / 2) = 1 := by linarith
  constructor <;> intro h' <;> linarith only [h', congrArg (fun a : ℝ => k * a) e]

end SquarePacking.Narrow
