module

public import SquarePacking.SquareCovering.Profile.Cuts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Joining blocks and paying for the retired columns -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Profile

open Construction


/-- `d` is the inverse square root of the initial tilt. -/
structure Finish (a : Timing) (d C : ℝ) : Prop where
  large : 1 ≤ d
  scale : a.t * d ^ 2 = 1
  price : 1 ≤ C
  columns : ∀ {b : ℕ} {T p : ℝ}, 0 < b → a.t ≤ p → p ≤ 2 * a.t →
    29 ≤ a.t ^ 2 * (T - p * b) →
    Build univ (b * T - p * (b : ℝ) ^ 2 / 2 + C * (d ^ 2 + a.t * d * b)) (retired b T p)
  cap : ∀ {N : ℕ} {W T q ω A : ℝ},
    1 / 4 ≤ a.t ^ 2 * N → a.t ^ 2 * N ≤ 12 →
    N - 4 ≤ W → W ≤ N + 4 → 29 ≤ a.t ^ 2 * T → a.t ^ 2 * T ≤ 40 →
    a.t ≤ q → 0 ≤ ω → q + ω ≤ 3 * a.t → 0 ≤ A → A ≤ N →
    Build univ (W * T + a.z * T ^ 2 / 2 - wedge N q ω A + C * d ^ 3) (tip W T a.z q ω A)

namespace State

variable {a : Timing} {d C : ℝ} (s : State a)

def target (d C : ℝ) :=
  balance s.W s.T s.q s.N a.z + C * (10000 * a.t * s.T + a.t * d * s.N + 10 * d ^ 3)

theorem ns (h : Finish a d C) : a.t * s.N ≤ 12 * d ^ 2 := by
  apply le_of_mul_le_mul_left _ a.pos
  linarith only [s.sizes.2.1, h.scale]

theorem terminal (h : Finish a d C) (stop : a.t ^ 2 * s.T ≤ 40) :
    Build univ (s.target d C) (tail s.W s.T a.z s.q) := by
  have ht := a.pos
  have hd := zero_lt_one.trans_le h.large
  have hc := zero_lt_one.trans_le h.price
  have := s.tp
  have cap := h.cap s.sizes.1 s.sizes.2.1 s.width.1
    (by linarith only [s.width.2] : s.W ≤ s.N + 4) s.top stop s.lo
    (le_refl (0 : ℝ)) (by linarith only [s.small, ht]) (le_refl 0) (Nat.cast_nonneg s.N)
  refine cap.mono ?_ ?_
  · unfold wedge target balance
    linarith only [show 0 ≤ C * (10000 * a.t * s.T + a.t * d * s.N + 9 * d ^ 3) by positivity]
  · simp [tip, tail]

theorem shorten (h : Finish a d C) (long : 40 < a.t ^ 2 * s.T)
    (last : a.t ^ 2 * (s.T - s.rows) < 30) :
    Build univ (s.target d C) (tail s.W s.T a.z s.q) := by
  have ht := a.pos
  have hd := zero_lt_one.trans_le h.large
  have hc := zero_lt_one.trans_le h.price
  let m := ⌊s.T - 30 / a.t ^ 2⌋₊
  have two : 1 ≤ s.T - 30 / a.t ^ 2 := by
    rw [le_sub_comm, div_le_iff₀ (by positivity)]
    linarith only [long, a.tiny, a.small]
  have hm : 0 < m := Nat.le_floor (by simpa using two)
  have fl : (m : ℝ) ≤ s.T - 30 / a.t ^ 2 := Nat.floor_le (zero_le_one.trans two)
  have fr : s.T - 30 / a.t ^ 2 < m + 1 := Nat.lt_floor_add_one _
  have le : m ≤ s.rows := Nat.cast_le (α := ℝ) |>.mp (fl.trans (by
    rw [sub_le_iff_le_add', ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    linarith only [last]))
  let F := (m : ℝ) - s.q
  have one : s.q ≤ 1 := by linarith only [s.small, a.small]
  have fp : 0 ≤ F := sub_nonneg.mpr (one.trans (by exact_mod_cast hm))
  have mt : (m : ℝ) ≤ s.T := fl.trans (sub_le_self _ (by positivity))
  have zm : a.z * m ≤ 3 :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) a.zp.le).trans s.bounds.2
  have lo : 29 ≤ a.t ^ 2 * (s.T - F) := by
    rw [le_sub_comm, div_le_iff₀ (by positivity)] at fl
    unfold F
    linarith only [fl, mul_pos (sq_pos_of_pos ht) s.qp]
  have hi : a.t ^ 2 * (s.T - F) ≤ 40 := by
    rw [sub_lt_comm, lt_div_iff₀ (by positivity)] at fr
    unfold F
    linarith only [fr, mul_le_mul_of_nonneg_left one (sq_nonneg a.t), a.tiny, a.small]
  have slope : s.q + a.rise s.q ≤ 3 * a.t := by
    have better : a.rise s.q ≤ a.t := by
      apply le_of_mul_le_mul_right _ a.zp
      linarith only [a.rate s.lo s.small, mul_le_mul_of_nonneg_left a.lower ht.le]
    linarith only [s.small, better]
  have cap := h.cap s.sizes.1 s.sizes.2.1
    (show s.N - 4 ≤ s.W + a.z * F by linarith only [s.width.1, mul_nonneg a.zp.le fp])
    (by unfold F; linarith only [zm, s.width.2, mul_pos a.zp s.qp]) lo hi s.lo
    (a.inc _) slope (mul_nonneg s.rp.le (Nat.cast_nonneg m))
    (s.make hm le).length
  refine ((s.make hm le).build.union (cap.move 0 F)).mono ?_ ?_
  · change m * (s.N : ℝ) + _ ≤ _
    unfold target wedge balance F
    have cost := mul_le_mul_of_nonneg_right h.price
      (show 0 ≤ 10000 * a.t * s.T + a.t * d * s.N + 9 * d ^ 3 by have := s.tp; positivity)
    have pay : 50 * a.t * s.N ≤ 100 * a.t * s.T := by
      apply le_of_mul_le_mul_left _ ht
      linarith only [long, s.sizes.2.1]
    linarith only [cost, pay, s.bill hm le, mul_le_mul_of_nonneg_left mt ht.le,
      mul_pos ht s.tp, mul_nonneg (mul_pos ht hd).le (Nat.cast_nonneg s.N),
      pow_nonneg hd.le 3]
  · intro x y hx
    rcases le_total y (F + s.q * x + a.rise s.q * min x (a.run s.q * m)) with l | r
    · exact Or.inl (s.short_hit hm le hx l)
    · right
      simp only [tip, sub_zero]
      exact ⟨hx.1, by linarith only [hx.2.1], by linarith only [hx.2.2.1], by linarith only [r]⟩


private theorem full_cost (h : Finish a d C) {u : State a} {b : ℕ} (bw : (b : ℝ) ≤ s.W)
    (bn : u.N + b = s.N + 1) (p : u.q = s.nextSlope)
    (te : u.T = s.T - (s.rows - s.q + u.q * b))
    (we : u.W = s.W + a.z * (s.rows - s.q + u.q * b) - b) :
    s.rows * (s.N : ℝ) + (b * (s.T - (s.rows - s.q)) - u.q * (b : ℝ) ^ 2 / 2 +
      C * (d ^ 2 + a.t * d * b)) + u.target d C ≤ s.target d C := by
  have ht := a.pos
  have hd := zero_lt_one.trans_le h.large
  have hc := zero_lt_one.trans_le h.price
  have eq : (u.N : ℝ) + b = s.N + 1 := by exact_mod_cast bn
  let block := s.make s.rows_pos le_rfl
  have r := block.retired (T := s.T) (F := s.rows - s.q) u.qp.le
    (Nat.cast_nonneg b) (bw.trans s.width.2) eq
    (show s.N - 4 ≤ s.W + a.z * (s.rows - s.q) by
      linarith only [s.width.1, mul_pos a.zp s.full_height])
  have box : s.rows * (s.N : ℝ) + (b * (s.T - (s.rows - s.q)) -
      u.q * (b : ℝ) ^ 2 / 2) + balance u.W u.T u.q u.N a.z ≤
      balance s.W s.T s.q s.N a.z + 1510 * a.t * s.rows + 58 * a.t * s.N := by
    rw [we, te]
    have rebate := block.full_rebate
    rw [← block.rebate] at rebate
    dsimp only [block, make, makeAt] at r rebate
    rw [show u.q - s.q = a.rise s.q by rw [p, nextSlope]; ring] at r
    linarith only [r, rebate, s.bill s.rows_pos le_rfl,
      mul_le_mul_of_nonneg_right u.small (Nat.cast_nonneg s.N)]
  have step : d ^ 2 ≤ 2 * a.t * s.rows := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [h.scale, s.bounds.1, mul_le_mul_of_nonneg_right a.upper
      (Nat.cast_nonneg s.rows)]
  have tiny : a.t * d ≤ d ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_right (show a.t ≤ d by
      linarith only [a.small, h.large]) hd.le]
  have one : 1 ≤ (s.rows : ℝ) := by exact_mod_cast s.rows_pos
  have move : a.t * u.T ≤ a.t * s.T - a.t * s.rows / 2 := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (show u.T ≤ s.T - s.rows / 2 by
        linarith only [te, s.small, a.small, one, mul_nonneg u.qp.le (Nat.cast_nonneg b)]) ht.le)
    exact le_of_eq (by ring)
  have pay := mul_le_mul_of_nonneg_left
    (show 1510 * a.t * s.rows + 58 * a.t * s.N + d ^ 2 + a.t * d * b +
      10000 * a.t * u.T + a.t * d * u.N ≤ 10000 * a.t * s.T + a.t * d * s.N by
        linarith only [move, step, s.ns h, tiny, sq_nonneg d,
          congrArg (a.t * d * ·) eq]) hc.le
  unfold target
  linarith only [box, pay, mul_le_mul_of_nonneg_right h.price
    (show 0 ≤ 1510 * a.t * s.rows + 58 * a.t * s.N by positivity)]

/-- Each step removes at least one unit of height. The price of
retired columns telescopes against the available number of columns. -/
theorem run (h : Finish a d C) :
    Build univ (s.target d C) (tail s.W s.T a.z s.q) := by
  suffices ∀ j : ℕ, s.T ≤ j →
      Build univ (s.target d C) (tail s.W s.T a.z s.q) from this _ (Nat.le_ceil _)
  intro j
  induction j generalizing s with
  | zero =>
    intro le
    exact (s.tp.not_ge (by simpa using le)).elim
  | succ j ih =>
    intro le
    rcases le_or_gt (a.t ^ 2 * s.T) 40 with stop | long
    · exact s.terminal h stop
    rcases lt_or_ge (a.t ^ 2 * (s.T - s.rows)) 30 with short | full
    · exact s.shorten h long short
    obtain ⟨u,b,hb,bw,bn,p,te,we⟩ := s.reset full
    have step : 1 ≤ (s.rows : ℝ) - s.q := by
      apply le_of_mul_le_mul_left _ a.zp
      linarith only [s.step_size, a.zt, a.small]
    have lt : u.T ≤ j := by
      push_cast at le
      linarith only [te, step, le, mul_nonneg u.qp.le (Nat.cast_nonneg b)]
    have rem : (s.rows : ℝ) ≤ s.T := sub_nonneg.mp
      (nonneg_of_mul_nonneg_right (by linarith only [full] :
        0 ≤ a.t ^ 2 * (s.T - s.rows)) (sq_pos_of_pos a.pos))
    let F := (s.rows : ℝ) - s.q
    have col := h.columns (T := s.T - F) hb u.lo u.small (by
      rw [show s.T - F - u.q * b = u.T by unfold F; linarith only [te]]
      exact u.top)
    have cap := (ih u lt).move b (F + u.q * b)
    refine (((s.make s.rows_pos le_rfl).build.union (col.move 0 F)).union cap).mono
      (s.full_cost h bw bn p te we) ?_
    intro x y hx
    rcases le_total y (F + u.q * x) with before | after
    · rw [p] at before
      exact Or.inl (Or.inl (s.full_hit rem hx before))
    rcases le_total x (b : ℝ) with left | right
    · left; right
      simp only [retired, sub_zero]
      exact ⟨hx.1, left, by linarith only [after], by linarith only [hx.2.2.1]⟩
    right
    unfold tail F
    unfold F at after
    exact ⟨sub_nonneg.mpr right, by linarith only [we, hx.2.1],
      by linarith only [te, hx.2.2.1], by linarith only [after]⟩

end State
end SquarePacking.SquareCovering.Profile
