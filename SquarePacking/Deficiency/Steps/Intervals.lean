module

public import SquarePacking.Deficiency.Steps.Join
public import SquarePacking.Deficiency.Steps.Overlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From a reusable corner to bounds for every starting index -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.Deficiency.Steps

open WastedSpace.Staircase


/-- A notched packing of deficiency at most a. -/
private def viable (k a : ℕ) := Notched k ((k : ℝ) ^ 2 - a)

private theorem cost (k : ℕ) :
    (packingDeficiency k : ℝ) = (k : ℝ) ^ 2 - strictPackingNumber k := by
  rw [packingDeficiency, Nat.cast_sub (strictPackingNumber_le_sq k), Nat.cast_pow]

private theorem viable.bound {k a : ℕ} (hk : 1 ≤ k) (f : viable k a) :
    packingDeficiency k ≤ a := by
  have h := Notched.count_le hk f
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [cost]
  linarith

private theorem start (test : CornerTest) {k : ℕ} (hk : 2 ≤ k) :
    viable k (packingDeficiency k + 1) := by
  obtain ⟨d, hd, f⟩ := strict (k := k) (by omega)
  unfold viable
  rw [Nat.cast_add, cost, Nat.cast_one,
    show (k : ℝ) ^ 2 - ((k ^ 2 - strictPackingNumber k : ℝ) + 1) =
      strictPackingNumber k - 1 by ring]
  exact (cut test hd f).2

/-- At side two the initial notch costs nothing. -/
private theorem seed : viable 2 3 := by
  have grid : Fit (box 1 1) 1 := by simpa using Fits.grid (A := univ) (mem_univ _) 1 1
  unfold viable
  norm_num
  refine ⟨1 / 8, by norm_num, grid.move (3 / 4) (1 / 2) ?_⟩
  rintro p ⟨x, x', y, y'⟩
  dsimp [room, free]
  exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, .inl (by linarith)⟩

private theorem grow (test : ChainTest) {k a : ℕ} (hk : 2 ≤ k) (f : viable k a) (r : ℕ) :
    viable (k + r) (a + r) := by
  induction r with
  | zero => exact f
  | succ r ih =>
    unfold viable
    rw [Nat.add_succ, Nat.add_succ a]
    have alg : (((k + r + 1 : ℕ) : ℝ) ^ 2 - ((a + r + 1 : ℕ) : ℝ)) =
        ((k + r : ℕ) : ℝ) ^ 2 - ((a + r : ℕ) : ℝ) + 2 * (k + r : ℕ) := by push_cast; ring
    rw [alg]
    exact border test (by omega) ih

private theorem add_cost (test : ChainTest) {k l a : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (f : viable k a) : packingDeficiency (k + l) ≤ a + packingDeficiency l := by
  have le := splice test hk hl f
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [cost, Nat.cast_add, Nat.cast_add, cost]
  linarith

theorem one : packingDeficiency 1 = 1 := by
  have h := packingDeficiency_eq_cStar_add_one (k := 1) (by decide)
  unfold packingDeficiency at *
  norm_num at *
  omega

private theorem from_one (test : ChainTest) {k : ℕ} (hk : 2 ≤ k) :
    packingDeficiency k ≤ k + 1 := by
  have f := grow test (by decide) seed (k - 2)
  rw [show 2 + (k - 2) = k by omega, show 3 + (k - 2) = k + 1 by omega] at f
  exact f.bound (by omega)

theorem extend (cornerTest : CornerTest) (chainTest : ChainTest) {k : ℕ}
    (hk : 1 ≤ k) (r : ℕ) : packingDeficiency (k + r) ≤ packingDeficiency k + r + 1 := by
  by_cases h : 2 ≤ k
  · have le := (grow chainTest h (start cornerTest h) r).bound (by omega)
    omega
  have : k = 1 := by omega
  subst k
  cases r with
  | zero => simp
  | succ r =>
    rw [one]
    exact from_one chainTest (by omega)

/-- One competitor for the minimum. The last competitor needs the
overlap lemma, since a newly cut notch would lose one too many. -/
theorem interval (cornerTest : CornerTest) (chainTest : ChainTest)
    {k r t : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (ht : 1 ≤ t) (le : t ≤ r + 1) :
    packingDeficiency (k + r) + t ≤ packingDeficiency k + packingDeficiency t + r + 1 := by
  by_cases h : t = 1
  · subst t
    rw [one]
    have := extend cornerTest chainTest hk r
    omega
  by_cases h' : k = 1
  · subst k
    rw [one]
    have bound := extend cornerTest chainTest ht (1 + r - t)
    rw [show t + (1 + r - t) = 1 + r by omega] at bound
    omega
  by_cases last : t = r + 1
  · have bound := overlap cornerTest (k := k) (l := t) (by omega) (by omega)
    rw [show k + t - 1 = k + r by omega] at bound
    omega
  have grow' := grow chainTest (k := t) (by omega) (start cornerTest (by omega)) (r - t)
  rw [show t + (r - t) = r by omega] at grow'
  have bound := add_cost chainTest (l := k) (by omega) (by omega) grow'
  rw [Nat.add_comm r k] at bound
  omega

end SquarePacking.Deficiency.Steps
