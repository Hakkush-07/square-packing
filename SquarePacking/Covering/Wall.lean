module

public import SquarePacking.Covering.Sections
import Mathlib.Tactic.IntervalCases

/-! # Uniform rows along a wall

Use one coordinate for the distance from the wall, integrating out the
tangential coordinate. The distribution at the beginning and end of
a row determines its entire pointwise load.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Covering.Wall

/-- Distribution function of the uniform law on [a,a+w]. -/
def level (a w y : ℝ) := (max (y - a) 0 - max (y - a - w) 0) / w

/-- A tilted row of weight c advances the starting distribution by c.
The first coordinate here measures distance from the wall. -/
theorem row {c s : ℝ} (q : UnitSquare) (hc : 0 < c) (hs : 0 < s)
    (hcos : Real.cos q.angle = c) (hsin : |Real.sin q.angle| = s)
    {a : ℝ} (center : q.center.1 = a + (c + s) / 2) (y : ℝ) :
    c * chord q y = level a s y - level (a + c) s y := by
  have hit := chord_eq_tent q (by norm_num : (0 : ℝ) < 1) hc hs hcos hsin y
  simp only [one_mul, center] at hit
  rw [show (c + s) / 2 - (y - (a + (c + s) / 2)) = c + s - (y - a) by ring] at hit
  rw [level, level, ← sub_div, eq_div_iff hs.ne']
  rw [mul_right_comm, hit]
  unfold tent
  grind

theorem subdivide {s : ℝ} (hs : 0 < s) (a y : ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, level (a + i * s) s y = k * level a (k * s) y := by
  have sum : ∑ i ∈ Finset.range k, level (a + i * s) s y =
      (max (y - a) 0 - max (y - a - k * s) 0) / s := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, level, ← add_div]
      push_cast
      rw [show y - (a + k * s) = y - a - k * s by ring,
        show y - a - ((k : ℝ) + 1) * s = y - a - k * s - s by ring]
      ring
  rw [sum, level]
  by_cases hk : k = 0
  · simp [hk]
  field_simp

theorem level_le_one {w : ℝ} (hw : 0 < w) (a y : ℝ) : level a w y ≤ 1 := by
  rw [level, div_le_one hw]
  grind

theorem delay {a b w : ℝ} (hw : 0 < w) (le : a ≤ b) (y : ℝ) :
    level b w y ≤ level a w y := by
  unfold level
  apply div_le_div_of_nonneg_right _ hw.le
  grind

theorem double {w : ℝ} (hw : 0 < w) (a y : ℝ) :
    level a (2 * w) y = (level a w y + level (a + w) w y) / 2 := by
  have eq := subdivide hw a y 2
  norm_num [Finset.sum_range_succ] at eq
  linarith

/-- Equal weights on the upright and shortened paths. Each path telescopes. -/
def stage (a w N T y : ℝ) :=
  ((level a w y - level (a + N) w y) +
    (level a w y - level (a + N - T) w y)) / 2

theorem join {w T : ℝ} (hw : 0 < w) (short : T ≤ w) (a N y : ℝ) :
    stage a w N T y + level (a + N - T) (2 * w) y ≤ level a w y := by
  rw [double hw, stage]
  linarith only [delay hw (show a + N ≤ a + N - T + w by linarith) y]

def shortening (s : ℝ) := 1 - Real.sqrt (1 - s ^ 2)

theorem shortening_bounds {s : ℝ} (hs : 0 < s) (small : s ≤ 1 / 2) :
    s ^ 2 / 2 ≤ shortening s ∧ shortening s ≤ s ^ 2 := by
  have n : 0 ≤ 1 - s ^ 2 := by nlinarith
  have sq := Real.sq_sqrt n
  have p := Real.sqrt_nonneg (1 - s ^ 2)
  have upper : Real.sqrt (1 - s ^ 2) ≤ 1 := by nlinarith
  unfold shortening
  constructor <;> nlinarith [sq_nonneg (1 - Real.sqrt (1 - s ^ 2))]

/-- A batch uses finitely many tilted rows. For each sine, the interval
of width w can be subdivided into whole pieces of that length. -/
inductive Batch (w : ℝ) : ℝ → ℝ → Prop
  | repeatRows (s : ℝ) (hs : 0 < s) (small : s ≤ 1 / 2)
      (divide : ∃ n : ℕ, w = n * s) (q : ℕ) : Batch w q (q * shortening s)
  | append {N T n t : ℝ} (h : Batch w N T) (g : Batch w n t) : Batch w (N + n) (T + t)

theorem Batch.bounds {w N T : ℝ} (rows : Batch w N T) : 0 ≤ T ∧ T ≤ N := by
  induction rows with
  | repeatRows s hs small _ q =>
    have h := shortening_bounds hs small
    exact ⟨mul_nonneg (by positivity) (by nlinarith),
      mul_le_of_le_one_right (by positivity) (by nlinarith)⟩
  | append _ _ a b => exact ⟨add_nonneg a.1 b.1, add_le_add a.2 b.2⟩

private theorem Batch.twice {w N T : ℝ} (rows : Batch (w / 2) N T) :
    Batch w N T := by
  induction rows with
  | repeatRows s hs small divide q =>
    obtain ⟨n, hn⟩ := divide
    refine .repeatRows s hs small ⟨2 * n, ?_⟩ q
    push_cast
    linarith
  | append _ _ a b => exact .append a b

/-- Greedily shorten at successive dyadic sines. Each refinement after
the first needs at most eight additional steps. -/
theorem greedy (j : ℕ) {w t : ℝ} (pos : 0 < w) (small : w ≤ 1 / 2) (ht : 0 ≤ t) :
    ∃ N T, Batch w N T ∧ 0 ≤ t - T ∧ t - T ≤ (w / 2 ^ j) ^ 2 ∧
      N ≤ 2 * t / w ^ 2 + 8 * j := by
  induction j generalizing w t
  all_goals
    let q := ⌊t / shortening w⌋₊
    obtain ⟨lo, hi⟩ := shortening_bounds pos small
    have hp : 0 < shortening w := by nlinarith
    have first : Batch w q (q * shortening w) :=
      .repeatRows w pos small ⟨1, by simp⟩ _
    have floor : (q : ℝ) * shortening w ≤ t := (le_div_iff₀ hp).mp
      (Nat.floor_le (div_nonneg ht hp.le))
    have next : t - q * shortening w ≤ w ^ 2 := by
      have l : t / shortening w < q + (1 : ℝ) := Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hp] at l
      linarith
    have size : (q : ℝ) ≤ 2 * t / w ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [floor, mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α := ℝ) q)]
    first
    | exact ⟨_, _, first, sub_nonneg.mpr floor, by simpa using next, by simpa using size⟩
    | rename_i j ih
      obtain ⟨n, u, rows, low, up, count⟩ :=
        ih (half_pos pos) (by linarith) (sub_nonneg.mpr floor)
      refine ⟨_, _, first.append rows.twice, by linarith only [low], ?_, ?_⟩
      · rw [pow_succ' (2 : ℝ) j, ← div_div]
        linarith only [up]
      · have le : 2 * (t - q * shortening w) / (w / 2) ^ 2 ≤ 8 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        push_cast
        linarith only [size, count, le]

/-- A finite sequence of width doublings, then uniform upright centers.
The output records the first height of the upright tail, the preceding
mass and the complete load as a function of height. -/
inductive Profile : ℝ → ℝ → ℝ → ℝ → (ℝ → ℝ) → Prop
  | tail (a : ℝ) : Profile a 1 (a + 1 / 2) 0 (level a 1)
  | layer {a w N T z M : ℝ} {f : ℝ → ℝ} (hw : 0 < w) (small : w ≤ 1 / 2)
      (rows : Batch w N T) (short : T ≤ w)
      (next : Profile (a + N - T) (2 * w) z M f) :
      Profile a w z (N - T / 2 + M) (fun y => stage a w N T y + f y)

theorem Profile.load {a w z M : ℝ} {f : ℝ → ℝ} (P : Profile a w z M f) (y : ℝ) :
    0 ≤ f y ∧ f y ≤ level a w y := by
  induction P with
  | tail a =>
    rw [level]
    constructor
    · exact div_nonneg (sub_nonneg.mpr (max_le_max (by linarith) le_rfl)) zero_le_one
    · exact le_rfl
  | layer hw _ rows short _ ih =>
    obtain ⟨t, tn⟩ := rows.bounds
    constructor
    · refine add_nonneg (div_nonneg (add_nonneg (sub_nonneg.mpr ?_)
        (sub_nonneg.mpr ?_)) (by norm_num)) ih.1
      · exact delay hw (by linarith) _
      · exact delay hw (by linarith) _
    exact (add_le_add le_rfl ih.2).trans (join hw short _ _ _)

theorem Profile.height {a w z M : ℝ} {f : ℝ → ℝ} (P : Profile a w z M f) :
    a + 1 / 2 ≤ z := by
  induction P with
  | tail => exact le_rfl
  | layer _ _ rows _ _ ih => linarith [rows.bounds.2]

private theorem build (m n : ℕ) (le : n ≤ m) (a : ℝ) :
    ∃ z M f, Profile a (1 / 2 ^ n) z M f ∧
      z ≤ a + 1 / 2 + 4 * 2 ^ n + 8 * n * m ∧
      z - M ≤ a + (1 / 2 ^ n) / 2 + n * (1 / (2 : ℝ) ^ m) ^ 2 / 2 := by
  induction n generalizing a with
  | zero =>
    simp only [pow_zero, div_one, Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero]
    exact ⟨_, _, _, .tail a, by linarith, by linarith⟩
  | succ n ih =>
    let w := 1 / (2 : ℝ) ^ (n + 1)
    let j := m - (n + 1)
    have small : w ≤ 1 / 2 := by
      unfold w
      gcongr
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ n + 1 by omega)
    have hw : 0 < w := by unfold w; positivity
    obtain ⟨N, T, rows, low, up, count⟩ := greedy j hw small hw.le
    rw [show w / 2 ^ j = 1 / 2 ^ m by
      unfold w
      rw [div_div, ← pow_add, Nat.add_sub_of_le le]] at up
    have nd : N ≤ 2 * 2 ^ (n + 1) + 8 * (m : ℝ) := by
      rw [show 2 * w / w ^ 2 = 2 * 2 ^ (n + 1) by unfold w; field_simp] at count
      exact count.trans (by gcongr; exact Nat.sub_le _ _)
    obtain ⟨z, M, f, next, dep, cost⟩ := ih (by omega) (a + N - T)
    have dw : 1 / 2 ^ n = 2 * w := by unfold w; rw [pow_succ]; field_simp
    rw [dw] at next cost
    refine ⟨_, _, _, .layer hw small rows (sub_nonneg.mp low) next, ?_, ?_⟩
    · rw [pow_succ] at nd ⊢
      push_cast
      linarith only [dep, nd, rows.bounds.1]
    · push_cast
      change z - _ ≤ a + w / 2 + _
      linarith only [cost, up]

private theorem powers (m : ℕ) : (m : ℝ) ^ 2 ≤ 2 * 2 ^ m ∧ 2 * (m : ℝ) ≤ 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    by_cases small : m ≤ 2
    · interval_cases m <;> norm_num
    rw [pow_succ (2 : ℝ)]
    push_cast
    have lo : (3 : ℝ) ≤ m := by exact_mod_cast Nat.lt_of_not_ge small
    constructor <;> nlinarith [ih.1, ih.2]

/-- At depth at least 22 times 2^m the lost mass is at most 2^(-m).
All sines used by the greedy construction are at most one half. -/
theorem profile (m : ℕ) {H : ℝ} (depth : 22 * (2 : ℝ) ^ m ≤ H) :
    ∃ z M f, Profile ((1 / 2 ^ m) / 10) (1 / 2 ^ m) z M f ∧
      z ≤ H ∧ H - 1 / 2 ^ m ≤ M + (H - z) ∧ ∀ y, 0 ≤ f y ∧ f y ≤ 1 := by
  obtain ⟨z, M, f, p, h, loss⟩ := build m m le_rfl ((1 / 2 ^ m) / 10)
  have big : 1 ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have small : 1 / (2 : ℝ) ^ m ≤ 1 := (div_le_one (by positivity)).mpr big
  obtain ⟨sq, lin⟩ := powers m
  refine ⟨z, M, f, p, ?_, ?_, fun y =>
    ⟨(p.load y).1, (p.load y).2.trans (level_le_one (by positivity) _ _)⟩⟩
  · linarith only [h, sq, big, small, depth]
  · have e : (m : ℝ) * (1 / (2 : ℝ) ^ m) ^ 2 ≤ (1 / 2 ^ m) / 2 := by
      field_simp
      simpa only [mul_comm (m : ℝ)] using lin
    linarith only [loss, e, show 0 < 1 / (2 : ℝ) ^ m by positivity]

/-- Choose the finest level affordable at the prescribed real depth. -/
theorem at_depth {H : ℝ} (depth : 22 ≤ H) :
    ∃ m : ℕ, ∃ z M f, Profile ((1 / 2 ^ m) / 10) (1 / 2 ^ m) z M f ∧
      z ≤ H ∧ H - 44 / H < M + (H - z) ∧ ∀ y, 0 ≤ f y ∧ f y ≤ 1 := by
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (show 1 ≤ H / 22 by linarith)
    (by norm_num : (1 : ℝ) < 2)
  obtain ⟨z, M, f, rows, h, mass, load⟩ := profile m (H := H) (by linarith)
  have small : 1 / (2 : ℝ) ^ m < 44 / H := by
    rw [div_lt_div_iff₀ (by positivity) (by linarith : 0 < H)]
    rw [pow_succ] at hi
    linarith
  exact ⟨m, z, M, f, rows, h, by linarith, load⟩

end SquarePacking.Covering.Wall
