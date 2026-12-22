module

public import SquarePacking.WastedSpace.CompressionAngles.Alignment
public import SquarePacking.WastedSpace.CompressionAngles.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The common cut for the upright rows -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.CompressionAngles

open Staircase Set

/-- N is the last base level. Every slab is active above N. -/
structure Cut (e : End) where
  N : ℕ
  F : ℝ
  u : ℝ
  nle : N ≤ e.W
  lo : e.cut e.I ≤ F
  hi : F < e.cut e.I + 1
  fits : F ≤ e.h
  pos : 0 < u
  le : u ≤ e.p
  small : u ≤ 1
  early : ∀ j < N, (e.active j).card < e.I
  late : ∀ j ≥ N, (e.active j).card = e.I
  rounding : ∀ j < N, e.J 0 ≤ j →
    Int.fract (F - (j + 1) * u - (e.cut (e.active j).card - j * e.p)) ≤ e.d - 1

namespace End

variable (e : End)

/-- Each interior row is cut at the same phase. The clipped part
below the first column will be charged separately. -/
theorem cut_exists {P A : ℝ} (hp : 0 < P) (intercept : 0 ≤ A)
    (levels : ∀ i, e.J i = ⌊A + i / P⌋₊) (many : 0 < e.I)
    (space : e.cut e.I + 1 ≤ e.h) (ds : e.d < 2) (ps : e.p ≤ 1)
    (pos : 0 < e.p - P * (e.d - 1)) :
    ∃ c : Cut e, c.u = e.p - P * (e.d - 1) := by
  have dl : 1 ≤ e.d := by linarith [e.cd, mul_le_of_le_one_left e.dp.le e.cl.le]
  let N := e.J (e.I - 1)
  have hi : e.I - 1 < e.I := by omega
  have early (j : ℕ) (h : j < N) : (e.active j).card < e.I := by
    rw [← Finset.card_range e.I]
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun sub => ?_⟩
    exact h.not_ge (Finset.mem_filter.mp (sub (Finset.mem_range.mpr hi))).2
  have late (j : ℕ) (h : N ≤ j) : (e.active j).card = e.I := by
    unfold active
    rw [Finset.filter_true_of_mem, Finset.card_range]
    exact fun i hi => (e.mono (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))).trans h
  obtain ⟨F, hf, align⟩ := aligned_cut (P := P) (sub_nonneg.mpr dl)
    (by linarith : e.d - 1 < 1) e.p A (e.cut 0) (e.cut e.I)
  have le : e.p - P * (e.d - 1) ≤ e.p :=
    sub_le_self _ (mul_nonneg hp.le (sub_nonneg.mpr dl))
  refine ⟨⟨N, F, _, e.low _ hi, hf.1, hf.2, hf.2.le.trans space, pos, le,
    le.trans ps, early, late, ?_⟩, rfl⟩
  intro j hj j0
  let R := ⌈P * ((j : ℝ) + 1 - A)⌉
  have equiv (i : ℕ) : e.J i ≤ j ↔ (i : ℤ) < R := by
    have h := active_iff (A := A) hp (i : ℤ) (j : ℤ)
    rw [Int.cast_natCast, Int.cast_natCast,
      ← Int.natCast_floor_eq_floor (by positivity : 0 ≤ A + (i : ℝ) / P)] at h
    rw [levels]
    exact Int.ofNat_le.symm.trans h
  have rpos := (equiv 0).mp j0
  have rle := not_lt.mp (mt (equiv (e.I - 1)).mpr (not_le.mpr hj))
  have count : e.active j = Finset.range R.toNat := by
    ext i
    simp only [active, Finset.mem_filter, Finset.mem_range, equiv]
    omega
  have a := align (j : ℤ)
  dsimp only at a
  push_cast at a
  rw [count, Finset.card_range]
  have eq : e.cut R.toNat = e.cut 0 + (R : ℝ) * (1 + (e.d - 1)) := by
    have x : (R.toNat : ℝ) = (R : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ R)
    unfold cut
    rw [x]
    push_cast
    ring
  rw [eq]
  exact a

end End

end SquarePacking.WastedSpace.CompressionAngles
