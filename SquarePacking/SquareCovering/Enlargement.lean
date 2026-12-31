module

public import SquarePacking.SquareCovering.Basic

/-! # Strict enlargement and the inverse covering problem

For each integer `k` we minimize over all positive increments. An optimizing
increment also works for every smaller positive increment, so this gives
the right-hand value of the covering count. The strict comparison with the
supremal side needs no assumption that a maximizing cover exists.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace SquarePacking.SquareCovering

variable {b d : ℕ∞} {n m k : ℕ} {L ε : ℝ}

/-- The supremal side `S(n)` coverable by `n` tiles. Adjoining zero gives
`S(0) = 0` without treating the singleton target as an empty set. -/
def side (b : ℕ∞) (n : ℕ) : ℝ :=
  sSup (insert 0 {L : ℝ | 0 < L ∧ CanCover b n L})

theorem sides_bound (b : ℕ∞) (n : ℕ) :
    √(n : ℝ) ∈ upperBounds (insert 0 {L : ℝ | 0 < L ∧ CanCover b n L}) := by
  intro L h
  rcases mem_insert_iff.mp h with rfl | ⟨hL, c⟩
  · exact Real.sqrt_nonneg _
  · exact Real.le_sqrt_of_sq_le (c.area hL.le)

theorem side_nonneg (b : ℕ∞) (n : ℕ) : 0 ≤ side b n :=
  le_csSup ⟨_, sides_bound b n⟩ (mem_insert _ _)

theorem side_le_sqrt (b : ℕ∞) (n : ℕ) : side b n ≤ √(n : ℝ) :=
  csSup_le (insert_nonempty ..) (fun _ h => sides_bound b n h)

@[simp] theorem side_zero (b : ℕ∞) : side b 0 = 0 :=
  le_antisymm (by simpa using side_le_sqrt b 0) (side_nonneg b 0)

theorem CanCover.le_side (h : CanCover b n L) : L ≤ side b n := by
  rcases le_or_gt L 0 with le | pos
  · exact le.trans (side_nonneg b n)
  · exact le_csSup ⟨_, sides_bound b n⟩ (mem_insert_of_mem _ ⟨pos, h⟩)

theorem lt_side_iff (hL : 0 ≤ L) :
    L < side b n ↔ ∃ R : ℝ, L < R ∧ CanCover b n R := by
  constructor
  · intro h
    obtain ⟨R, hR, lt⟩ :=
      (lt_csSup_iff ⟨_, sides_bound b n⟩ (insert_nonempty ..)).mp h
    rcases mem_insert_iff.mp hR with rfl | ⟨_, c⟩
    · exact (not_lt.mpr hL lt).elim
    · exact ⟨R, lt, c⟩
  · rintro ⟨R, lt, c⟩
    exact lt.trans_le c.le_side

theorem side_mono (b : ℕ∞) : Monotone (side b) := by
  intro n m le
  apply csSup_le (insert_nonempty ..)
  intro L h
  rcases mem_insert_iff.mp h with rfl | ⟨hL, c⟩
  · exact side_nonneg b m
  · exact (c.pad hL.le le).le_side

theorem side_mono_budget (n : ℕ) : Monotone fun b => side b n := by
  intro b d le
  apply csSup_le (insert_nonempty ..)
  intro L h
  rcases mem_insert_iff.mp h with rfl | ⟨_, c⟩
  · exact side_nonneg d n
  · exact (c.relax le).le_side

@[simp] theorem side_sq (hb : 1 ≤ b) (k : ℕ) : side b (k ^ 2) = k := by
  rcases Nat.eq_zero_or_pos k with rfl | pos
  · simp
  refine le_antisymm ((side_le_sqrt b (k ^ 2)).trans_eq ?_) (CanCover.grid hb pos).le_side
  rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg k)]

/-- The least number `Π(k)` of tiles needed to cover a square *strictly*
larger than the integer grid. The increment may depend on `k`. -/
def enlargement (b : ℕ∞) (k : ℕ) : ℕ :=
  sInf ((fun ε : ℝ => number b (k + ε)) '' Ioi 0)

theorem enlargement_isLeast (b : ℕ∞) (k : ℕ) :
    IsLeast ((fun ε : ℝ => number b (k + ε)) '' Ioi 0) (enlargement b k) :=
  ⟨Nat.sInf_mem (nonempty_Ioi.image _), fun _ h => Nat.sInf_le h⟩

theorem enlargement_attained (b : ℕ∞) (k : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ number b (k + ε) = enlargement b k :=
  (enlargement_isLeast b k).1

theorem enlargement_le (b : ℕ∞) (k : ℕ) (hε : 0 < ε) :
    enlargement b k ≤ number b (k + ε) :=
  (enlargement_isLeast b k).2 ⟨ε, hε, rfl⟩

/-- One count works for every sufficiently small positive increment. -/
theorem enlargement_stable (hb : 1 ≤ b) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioc 0 δ, number b (k + ε) = enlargement b k := by
  obtain ⟨δ, pos, opt⟩ := enlargement_attained b k
  refine ⟨δ, pos, fun ε h => le_antisymm ?_ (enlargement_le b k h.1)⟩
  exact (number_mono hb (add_le_add_right h.2 _)).trans_eq opt

theorem number_right (hb : 1 ≤ b) (k : ℕ) :
    ∀ᶠ L in 𝓝[>] (k : ℝ), number b L = enlargement b k := by
  obtain ⟨ε, pos, opt⟩ := enlargement_attained b k
  filter_upwards [Ioc_mem_nhdsGT (lt_add_of_pos_right (k : ℝ) pos)] with L h
  refine le_antisymm ((number_mono hb h.2).trans_eq opt) ?_
  simpa using enlargement_le b k (sub_pos.mpr h.1)

theorem enlargement_mono (hb : 1 ≤ b) : Monotone (enlargement b) := by
  intro k j le
  obtain ⟨ε, pos, opt⟩ := enlargement_attained b j
  exact (enlargement_le b k pos).trans
    ((number_mono hb (add_le_add_left (Nat.cast_le.mpr le) ε)).trans_eq opt)

theorem enlargement_le_of_budget (hb : 1 ≤ b) (le : b ≤ d) (k : ℕ) :
    enlargement d k ≤ enlargement b k := by
  obtain ⟨ε, pos, opt⟩ := enlargement_attained b k
  exact (enlargement_le d k pos).trans ((number_le_of_budget hb le _).trans_eq opt)

/-- Strict enlargement detects a strict inequality with the supremal side. -/
theorem enlargement_le_iff (hb : 1 ≤ b) :
    enlargement b k ≤ n ↔ (k : ℝ) < side b n := by
  rw [lt_side_iff (Nat.cast_nonneg k)]
  constructor
  · intro le
    obtain ⟨ε, pos, opt⟩ := enlargement_attained b k
    exact ⟨k + ε, lt_add_of_pos_right _ pos,
      (number_le_iff hb (by positivity)).mp (opt.trans_le le)⟩
  · rintro ⟨L, lt, c⟩
    have le := enlargement_le b k (sub_pos.mpr lt)
    rw [add_sub_cancel] at le
    exact le.trans c.number_le

theorem enlargement_isLeast_side (hb : 1 ≤ b) (k : ℕ) :
    IsLeast {n : ℕ | (k : ℝ) < side b n} (enlargement b k) :=
  ⟨(enlargement_le_iff hb).mp le_rfl, fun _ h => (enlargement_le_iff hb).mpr h⟩

theorem sq_lt_enlargement (hb : 1 ≤ b) (k : ℕ) : k ^ 2 < enlargement b k := by
  rw [← not_le, enlargement_le_iff hb, side_sq hb]
  exact lt_irrefl _

theorem enlargement_le_succ_sq (hb : 1 ≤ b) (k : ℕ) :
    enlargement b k ≤ (k + 1) ^ 2 := by
  rw [enlargement_le_iff hb, side_sq hb]
  simp

/-- The exact interval of tile counts on which the best side equals `k`. -/
theorem side_eq_integer_iff (hb : 1 ≤ b) :
    side b n = k ↔ k ^ 2 ≤ n ∧ n < enlargement b k := by
  rw [← not_le (a := enlargement b k), enlargement_le_iff hb, not_lt]
  constructor
  · intro eq
    have le := side_le_sqrt b n
    rw [eq, Real.le_sqrt (Nat.cast_nonneg k) (Nat.cast_nonneg n)] at le
    exact ⟨by exact_mod_cast le, eq.le⟩
  · rintro ⟨count, hi⟩
    exact le_antisymm hi ((side_sq hb k).symm.trans_le (side_mono b count))

end SquarePacking.SquareCovering
