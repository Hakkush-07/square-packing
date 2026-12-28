module

public import SquarePacking.Deficiency.Effective.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Moving cuts for a growing area correction

Measure time with the reciprocal of the coefficient of perimeter in
the flux or chord test. Different chord tests may win at different cuts.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.Finite.Growth

/-- The first coordinate is the budget spent so far. For a given ceiling
on this coordinate, each test gives an integrated lower rate of spending. -/
def Path {ι : Type} (r u V duration : ℝ) (rate : ℝ → ι → ℝ) : Prop :=
  ∃ spent time : ℝ → ℝ, 0 ≤ spent r ∧ spent u ≤ V ∧ ContinuousOn spent (Icc r u) ∧
    MonotoneOn spent (Icc r u) ∧ MonotoneOn time (Icc r u) ∧ duration ≤ time u - time r ∧
    ∀ a b s, r ≤ a → a ≤ b → b ≤ u → spent b ≤ s → s ≤ V →
      ∀ i, rate s i * (time b - time a) ≤ spent b - spent a

/-- At each right endpoint the checker may select any one of the tests. -/
def Fast {ι : Type} (V duration : ℝ) (rate : ℝ → ι → ℝ) : Prop :=
  ∃ (n : ℕ) (pick : ℕ → ι), 0 < n ∧
    (∀ i < n, 0 < rate ((i + 1 : ℝ) * (V / n)) (pick i)) ∧
    (∑ i ∈ Finset.range n, (V / n) / rate ((i + 1 : ℝ) * (V / n)) (pick i)) < duration

theorem no_path {ι : Type} {r u V duration : ℝ} {rate : ℝ → ι → ℝ}
    (ru : r ≤ u) (hv : 0 ≤ V) (test : Fast V duration rate) (path : Path r u V duration rate) :
    False := by
  obtain ⟨n, pick, hn, pos, total⟩ := test
  obtain ⟨spent, time, start, finish, cts, mono, _, lower, localBound⟩ := path
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have eq : (n : ℝ) * (V / n) = V := mul_div_cancel₀ _ hp.ne'
  refine total.not_ge (lower.trans (Deficiency.Effective.right_sum_of_nonneg ru
    (div_nonneg hv hp.le) start cts mono
    (fun i => rate ((i + 1 : ℝ) * (V / n)) (pick i)) pos ?_ (eq.symm ▸ finish : spent u ≤
      (n : ℝ) * (V / n)) hn))
  intro i hi a b ra ab bu cost
  apply localBound a b _ ra ab bu cost
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (i : ℝ) + 1 ≤ n)
    (div_nonneg hv hp.le)).trans eq.le

def movingTime : ℝ := 0.017 / (1 + 1.003 * 0.017)

def moving (E N r s : ℝ) (_ : Unit) :=
  E * (14 * N ^ 2 - 1 / (0.93 * E) -
    0.502 / (1 - r) * ((s / 1.15) ^ 2 + 1156 * (0.017 / E) ^ 2))

/-- Height, slope and taper width of a period-one test. -/
structure Chord where
  h : ℝ
  p : ℝ
  β : ℝ
  allowed : (h, p, β) ∈ ([(0.22, 1.6, 0.5), (0.30, 2, 0.5), (0.42, 2.4, 0.7),
    (0.55, 3, 0.8), (0.65, 5, 0.95), (0.55, 4, 0.85)] : List (ℝ × ℝ × ℝ))

def ρ : ℝ := 0.0153
def u : ℝ := 0.047
def cap : ℝ := 4.375 * 0.8853 / 2
def chordTime : ℝ := (u - ρ) / (0.5 + 1.003 * (u + ρ) / 2)

/-- Lower bound for the squared mean of the two directional square roots. -/
def meanSquare (y a j : ℝ) :=
  let d := max (y - a) 0
  (d + Real.sqrt (max (d ^ 2 - (j * a) ^ 2) 0)) / 2

def Chord.error (c : Chord) :=
  let H := max (c.h * (1 - c.h * (1 + 1 / c.p) / 2) / 0.9998) (c.h * (1 - c.β / 2))
  0.502 * (H + 1.003 * ρ * (c.h + c.p / 2)) + 0.669 * c.p * (1 - c.β) ^ 3 / c.β

/-- x and z are the normalized projection masses, j is their actual
relative imbalance at level ρ. Using a strictly positive upper bound for
x - z before division includes the degenerate case x = z. -/
def tapered (E N x z j V s : ℝ) (c : Chord) :=
  let μ := c.h * (0.97 - c.h * (1 + 1 / c.p) / 2)
  let loss := 1 + (c.β / 2 + 1.003 * ρ) / 0.8853 +
    (μ * (1 + 1 / c.p) / 2 + 0.03) / (2 * 0.8853)
  let D := meanSquare (14 - (2 + c.h * E) / (0.97 * μ * N ^ 8))
    (loss * z * E / (ρ * N ^ 8)) j
  let Q := x ^ 2 + x * z + (j * z) ^ 2 / 4 - max (1.5 * j * z - (x - z)) 0 ^ 2
  let J := min (s * (s + 2 * z)) (((u / ρ) ^ 2 - 1) * (1 - j ^ 2) * z ^ 2)
  (0.97 * μ * D * N ^ 2 / max (x - z) 0.00000001 -
    0.1255 * E * (Q + 2 * J) - c.p / 2 * (1 - (V - s) / 2.2) - c.error * x) / c.h

/-- Analytic alternatives for a putative counterexample to the coefficient 14. -/
structure Estimates (k r E N : ℝ) : Prop where
  signed : r ≤ 0.01 →
    k ≤ (1 + E) / 2 * (3.87 * E ^ 2 + 111 * Real.log (1 + E))
  flux : 0.01 ≤ r → r ≤ 0.93 → k ≤ E / r + 49.02 * E + 1.90 * E ^ 2 / (1 - r)
  contraction : 0.93 ≤ r → 7.033 - 27.728 * (1 - r) < E
  cut : 0.93 ≤ r → r ≤ 0.97 → Path 0 0.017 1.897 movingTime (moving E N r)
  chord : 0.97 ≤ r → ∃ x z j : ℝ, 0 ≤ z ∧ z ≤ x ∧ x ≤ cap ∧ 0 ≤ j ∧ j ≤ 1 ∧
    ∀ V ∈ Icc (2.2 - x) 2.2, Path ρ u V chordTime (tapered E N x z j V)

/-- Scalar enclosures checked by growth.py. -/
structure Tests (E N : ℝ) : Prop where
  signed : (1 + E) / 2 * (3.87 * E ^ 2 + 111 * Real.log (1 + E)) < 14 * N ^ 8
  flux : ∀ r ∈ Icc (0.01 : ℝ) 0.93, E / r + 49.02 * E + 1.90 * E ^ 2 / (1 - r) < 14 * N ^ 8
  cut : ∀ r ∈ Icc (0.93 : ℝ) 0.97, 7.033 - 27.728 * (1 - r) < E →
    Fast 1.897 movingTime (moving E N r)
  chord : 6.2 < E → ∀ x z j : ℝ, 0 ≤ z → z ≤ x → x ≤ cap → 0 ≤ j → j ≤ 1 →
    ∃ V ∈ Icc (2.2 - x) 2.2, Fast V chordTime (tapered E N x z j V)

theorem finite_bound {k r E N : ℝ} (test : Tests E N) (est : Estimates k r E N) :
    k < 14 * N ^ 8 := by
  rcases le_or_gt r 0.01 with h | h
  · exact (est.signed h).trans_lt test.signed
  rcases le_or_gt r 0.93 with f | f
  · exact (est.flux h.le f).trans_lt (test.flux r ⟨h.le, f⟩)
  have low := est.contraction f.le
  rcases le_or_gt r 0.97 with m | m
  · exact (no_path (by norm_num) (by norm_num) (test.cut r ⟨f.le, m⟩ low)
      (est.cut f.le m)).elim
  obtain ⟨x, z, j, hz, zx, hx, hj, high, paths⟩ := est.chord m.le
  obtain ⟨V, hv, ok⟩ := test.chord (by linarith) x z j hz zx hx hj high
  have pos : 0 ≤ V := by unfold cap at hx; linarith [hv.1]
  exact (no_path (by norm_num [ρ, u]) pos ok (paths V hv)).elim

end SquarePacking.Finite.Growth
