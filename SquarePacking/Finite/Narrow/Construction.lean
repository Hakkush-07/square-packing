module

public import SquarePacking.Finite.Narrow.Layout
import Mathlib.Tactic.Linarith

/-! # Packing the alternating row with two upright ends -/

@[expose] public section
noncomputable section

namespace SquarePacking.Narrow

open Real Set Finite.SevenDeletions.Projection

private theorem inside {p : UnitSquare} {W H r : ℝ} (x : radius p.angle (1, 0) = r)
    (y : radius p.angle (0, 1) = r) (l : r ≤ p.center.1) (b : r ≤ p.center.2)
    (u : p.center.1 + r ≤ W) (t : p.center.2 + r ≤ H) : p.closedTile ⊆ rect W H := by
  intro z hz
  obtain ⟨xl, xu⟩ := mem hz (1, 0)
  obtain ⟨yl, yu⟩ := mem hz (0, 1)
  simp only [upper, lower, coord, mul_one, mul_zero, add_zero, zero_add, x, y] at xl xu yl yu
  constructor <;> constructor <;> linarith

private theorem apart {p q : UnitSquare} {v : Point} (up : 0 < v.2)
    (sep : upper p v ≤ lower q v) : Disjoint p.openTile q.openTile := by
  refine disjoint_left.mpr fun {z} hz hq => ?_
  obtain ⟨ε, pos, inBall⟩ := Metric.isOpen_iff.mp p.isOpen_openTile z hz
  have hb : (z.1, z.2 + ε / 2) ∈ Metric.ball z ε := by
    simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt]
    constructor <;> constructor <;> linarith
  have le := (mem (p.openTile_subset_closedTile (inBall hb)) v).2.trans
    (sep.trans (mem (q.openTile_subset_closedTile hq) v).1)
  unfold coord at le
  linarith only [le, mul_pos pos up]

theorem straight {n : ℕ} {W H : ℝ} (lo : 1 ≤ W) (room : (n : ℝ) ≤ H) :
    Nonempty (Packing (Fin n) W H) := by
  let p : Fin n → UnitSquare := fun i => ⟨(1 / 2, i.val + 1 / 2), 0⟩
  have r : radius 0 (0, 1) = 1 / 2 := by norm_num [radius]
  have ord (i j : Fin n) (h : i < j) : Disjoint (p i).openTile (p j).openTile := by
    have e : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
    apply apart (v := (0, 1)) (by norm_num)
    simp only [upper, lower, coord, p, r]
    linarith
  refine ⟨⟨p, fun i => ?_, fun i j ne => ?_⟩⟩
  · have e : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    apply inside (p := p i) (W := W) (H := H) (r := 1 / 2) (by norm_num [p, radius]) r
    all_goals simp only [p]; linarith [Nat.cast_nonneg (α := ℝ) i.val]
  · exact ne.lt_or_gt.elim (ord i j) (fun h => (ord j i h).symm)

/-- Interior centres alternate between the two walls. The bias term
accounts for the different heights of the two contacts. -/
def tile (k : ℕ) (W x : ℝ) (i : ℕ) : UnitSquare :=
  if i = 0 then ⟨(1 / 2, 1 / 2), 0⟩
  else if i = k + 1 then
    ⟨(if k % 2 = 0 then W - 1 / 2 else 1 / 2, height k W x - 1 / 2), 0⟩
  else ⟨(if i % 2 = 0 then width x / 2 else W - width x / 2,
    1 + alpha W * x + (i - 1 : ℝ) * step W x +
      if i % 2 = 0 then riseB W x else riseA W x), tilt x⟩

private theorem contacts {k i : ℕ} {W x : ℝ} (hk : 1 ≤ k)
    (p : 0 < x) (q : x ≤ 1) (hi : W ≤ 2) (odd : Odd k → x = 1) (h : i ≤ k) :
    (tile k W x i).center.2 + width x / 2 ≤ (tile k W x (i + 1)).center.2 ∧
    Disjoint (tile k W x i).openTile (tile k W x (i + 1)).openTile := by
  obtain ⟨a, b⟩ := clearances p q hi
  have w : width x ≤ 2 := (width_bounds p).2.trans (by
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
  have u := mul_nonneg (show 0 ≤ alpha W by unfold alpha; linarith) p.le
  have e := rises W p
  have d : radius 0 (x, 1) = (x + 1) / 2 := by simp [radius, abs_of_pos p]
  obtain ⟨n, m⟩ := contact_normal x
  by_cases first : i = 0
  · subst i
    simp only [tile, ↓reduceIte, Nat.zero_add, show 1 ≠ k + 1 by omega,
      Nat.cast_one, show 1 % 2 ≠ 0 by decide]
    constructor
    · linarith
    · apply apart (v := (x, 1)) (by norm_num)
      simp only [upper, lower, coord, d, n, alpha, riseA]
      linarith
  by_cases last : i = k
  · subst i
    rcases Nat.mod_two_eq_zero_or_one k with even | ko
    · simp only [tile, first, show k ≠ k + 1 by omega,
        Nat.succ_ne_zero, even, ↓reduceIte, height]
      constructor
      · linarith
      · apply apart (v := (x, 1)) (by norm_num)
        simp only [upper, lower, coord, d, n]
        unfold alpha riseA at *
        linarith only [e]
    · have one := odd (Nat.odd_iff.mpr ko)
      subst x
      have same : riseA W 1 = riseB W 1 := by unfold riseA riseB; ring
      have g : radius 0 (-1, 1) = 1 := by norm_num [radius]
      simp only [tile, first, show k ≠ k + 1 by omega, Nat.succ_ne_zero, ko,
        ↓reduceIte, height]
      constructor
      · linarith
      · apply apart (v := (-1, 1)) (by norm_num)
        simp only [upper, lower, coord, g, m]
        unfold alpha riseA riseB at *
        linarith only [e, same]
  have i' : i ≠ k + 1 := by omega
  have j' : i + 1 ≠ k + 1 := by omega
  rcases Nat.mod_two_eq_zero_or_one i with even | io
  · simp only [tile, first, i', Nat.succ_ne_zero, j', even, show (i + 1) % 2 ≠ 0 by omega,
      ↓reduceIte, Nat.cast_add, Nat.cast_one]
    constructor
    · linarith
    · apply apart (v := (x, 1)) (by norm_num)
      simp only [upper, lower, coord, n]
      unfold riseA at *
      linarith only [e]
  · simp only [tile, first, i', Nat.succ_ne_zero, io, j',
      show (i + 1) % 2 = 0 by omega, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    constructor
    · linarith
    · apply apart (v := (-1, x)) p
      simp only [upper, lower, coord, m]
      have g : 2 * x * riseB W x = hyp x - (W - width x) :=
        mul_div_cancel₀ _ (by positivity : 2 * x ≠ 0)
      linarith only [g, congrArg (fun t => x * t) e]

/-- Adjacent tiles use their common supporting line. Two steps already
give a vertical separation of at least one tilted tile width. -/
theorem alternating {k : ℕ} {W H x : ℝ} (hk : 1 ≤ k) (lo : 1 ≤ W) (hi : W ≤ 2)
    (p : 0 < x) (q : x ≤ 1) (odd : Odd k → x = 1) (hw : √2 ≤ W)
    (room : height k W x ≤ H) :
    Nonempty (Packing (Fin (k + 2)) W H) := by
  let T := tile k W x
  have a (i : ℕ) (h : i ≤ k) := contacts hk p q hi odd h
  have d := (width_bounds p).1
  have fit := (width_bounds p).2.trans hw
  have gap {i j : ℕ} (lt : i < j) (bound : j ≤ k + 1) :
      (T i).center.2 + width x / 2 ≤ (T j).center.2 := by
    induction j with
    | zero => omega
    | succ j ih =>
      have edge := (a j (by omega)).1
      rcases (Nat.lt_succ_iff.mp lt).eq_or_lt with rfl | less
      · exact edge
      · exact (ih less (by omega)).trans ((le_add_of_nonneg_right (by linarith)).trans edge)
  have start : (T 0).center.2 = 1 / 2 := by simp [T, tile]
  have stop : (T (k + 1)).center.2 = height k W x - 1 / 2 := by simp [T, tile]
  have all := gap (Nat.zero_lt_succ k) le_rfl
  have cont (i : ℕ) (lim : i ≤ k + 1) : (T i).closedTile ⊆ rect W H := by
    by_cases zero : i = 0
    · subst i
      apply inside (p := T 0) (r := 1 / 2) (by norm_num [T, tile, radius])
        (by norm_num [T, tile, radius])
      all_goals simp only [start, show (T 0).center.1 = 1 / 2 by simp [T, tile]]; linarith
    by_cases last : i = k + 1
    · subst i
      apply inside (p := T (k + 1)) (r := 1 / 2) (by norm_num [T, tile, radius])
        (by norm_num [T, tile, radius])
      all_goals
        simp only [T, tile, Nat.succ_ne_zero, ↓reduceIte]
        first | linarith | (split <;> linarith)
    have angle : (T i).angle = tilt x := by simp [T, tile, zero, last]
    have u : (T i).center.1 = if i % 2 = 0 then width x / 2 else W - width x / 2 := by
      simp [T, tile, zero, last]
    obtain ⟨e, f⟩ := width_normal x p
    apply inside (p := T i) (r := width x / 2) (by rw [angle, e]) (by rw [angle, f])
    · rw [u]
      split <;> linarith
    · linarith only [gap (i := 0) (j := i) (by omega) lim, start]
    · rw [u]
      split <;> linarith
    · linarith only [gap (i := i) (j := k + 1) (by omega) le_rfl, stop, room]
  have rad (i : ℕ) : radius (T i).angle (0, 1) ≤ width x / 2 := by
    unfold T tile
    split_ifs <;> first | exact (width_normal x p).2.le | (norm_num [radius]; linarith)
  have ord (i j : ℕ) (lt : i < j) (lim : j ≤ k + 1) :
      Disjoint (T i).openTile (T j).openTile := by
    rcases (show i + 1 ≤ j from lt).eq_or_lt with e | e
    · subst j
      exact (a i (by omega : i ≤ k)).2
    apply apart (v := (0, 1)) (by norm_num)
    simp only [upper, lower, coord, mul_zero, mul_one, zero_add]
    linarith only [gap (show i < i + 1 by omega) (by omega), gap e lim, rad i, rad j]
  refine ⟨⟨fun i => T i.val, fun i => cont _ (by omega), fun i j ne => ?_⟩⟩
  rcases ne.lt_or_gt with h | h
  · exact ord i j h (by omega)
  · exact (ord j i h (by omega)).symm

theorem upper {k : ℕ} {W H : ℝ} (hk : 1 ≤ k) (lo : 1 ≤ W) (hi : W ≤ 2)
    (h : Admissible k W H) : Nonempty (Packing (Fin (k + 2)) W H) := by
  by_cases row : (k : ℝ) + 2 ≤ H
  · exact straight lo (by push_cast; exact row)
  obtain ⟨x, p, q, odd, room⟩ := h.resolve_left row
  exact alternating hk lo hi p q odd (wide p q hi (room.trans_lt (lt_of_not_ge row))) room

end SquarePacking.Narrow
