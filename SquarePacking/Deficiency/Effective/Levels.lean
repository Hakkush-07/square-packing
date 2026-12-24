module

public import SquarePacking.Deficiency.Effective.Budget
public import SquarePacking.Deficiency.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Two angle levels for nine through one hundred deletions

The analytic input is an integrated chord inequality for a hypothetical
compressed packing. The computational input involves only real numbers.
The test uses the actual imbalance rather than dividing by a possibly
zero projection length.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Deficiency.Effective

open Real

structure Levels where
  r : ℝ
  u : ℝ
  R : ℝ
  K : ℝ

def levels (d : ℕ) : Levels :=
  if d ≤ 15 then ⟨0.016, 0.047, 0.8853, 4.97⟩
  else if d ≤ 26 then ⟨0.010, 0.030, 0.874, 4.67⟩
  else if d ≤ 33 then ⟨0.006, 0.017, 0.867, 4.375⟩
  else if d ≤ 70 then ⟨0.007, 0.017, 0.867, 4.375⟩
  else ⟨0.005, 0.012, 0.869, 4.251⟩

def budget (d : ℕ) := (levels d).K * (levels d).R * d / 2

def sine (x : ℝ) := √((1 - √(1 - 4 * x ^ 2)) / 2)
def cosine (x : ℝ) := √(1 - sine x ^ 2)

/-- Lower bound on the elapsed time in the perimeter test. -/
def duration (l : Levels) :=
  (l.u - l.r) / (1 / 2 + (l.r + l.u) / (2 * cosine l.u ^ 2))

structure Trial where
  h : ℝ
  p : ℝ
  β : ℝ
  hp : 1 ≤ p
  pos : 0 < h
  limit : h ≤ p / (1 + p)
  half : 1 / 2 ≤ β
  full : β ≤ 1

def Trial.μ (q : Trial) := q.h * (1 - q.h * (1 + 1 / q.p) / 2)

def loss (l : Levels) (q : Trial) :=
  q.μ * (1 + (q.β + sine l.r) / l.R) + q.μ ^ 2 * (1 + 1 / q.p) / (4 * l.R)

def endCost (l : Levels) (q : Trial) :=
  let c := cosine l.r
  (min q.h (q.μ / c) + sine l.r * (q.h + q.p / 2)) / (c ^ 2 * (1 + c)) +
    2 * q.p * (1 - q.β) ^ 3 / (3 * q.β * c ^ 2)

/-- Mean capped integral, discarded projection weight, absolute imbalance. -/
structure PointData where
  A : ℝ
  Z : ℝ
  δ : ℝ
  nonneg : 0 ≤ δ
  imbalance : δ ≤ Z
  le : Z ≤ A

def PointData.G (z : PointData) := z.A - z.Z

def chord (d : ℕ) (k : ℝ) (z : PointData) (q : Trial) :=
  let Y := q.μ * k - q.h * d - 3
  let w := loss (levels d) q / (levels d).r
  ((√(Y - w * (z.Z + z.δ)) + √(Y - w * (z.Z - z.δ))) / 2) ^ 2

def cost (d : ℕ) (z : PointData) (q : Trial) (x : ℝ) :=
  let l := levels d
  let c := cosine l.u
  let Q := z.A ^ 2 + z.A * z.Z + z.δ ^ 2 / 4 - max 0 (3 * z.δ / 2 - z.G) ^ 2
  let D := min x ((l.u - l.r) * z.Z / l.r)
  let J := min (D * (D + 2 * z.Z)) (((l.u / l.r) ^ 2 - 1) * (z.Z ^ 2 - z.δ ^ 2))
  q.p * d / 2 + endCost l q * z.A + (Q + 2 * J) / (4 * c ^ 3 * (1 + c))

theorem chord_mono {d : ℕ} {k k' : ℝ} (z : PointData) (q : Trial) (le : k ≤ k') :
    chord d k z q ≤ chord d k' z q := by
  have pp := q.hp
  have pos : 0 < q.p := by linarith
  have lim : q.h * (1 + q.p) ≤ q.p := (le_div_iff₀ (by positivity)).mp q.limit
  have mean : 0 ≤ q.μ := by
    refine mul_nonneg q.pos.le ?_
    have h : q.h * (1 + 1 / q.p) ≤ 1 := by
      rw [mul_add, mul_one, ← mul_div_assoc, mul_one, ← le_sub_iff_add_le', div_le_iff₀ pos]
      linarith
    linarith
  unfold chord
  dsimp only
  gcongr

/-- The smaller radius uses the very same centre sets, at every level. -/
def SmallerRadius (d : ℕ) (A : ℝ) : Prop :=
  ∃ X Y : ℝ → Finset ℝ,
    IntervalIntegrable (mean X Y 0.867) volume 0 0.017 ∧
    IntervalIntegrable (mean X Y 0.8853) volume 0 0.016 ∧
    (∫ t in (0 : ℝ)..0.017, mean X Y 0.867 t) ≤ 0.867 * (4.375 * d / 2) ∧
    A = ∫ t in (0 : ℝ)..0.016, mean X Y 0.8853 t

theorem SmallerRadius.bound {d : ℕ} {A : ℝ} (h : SmallerRadius d A) :
    A ≤ 0.8853 * (4.375 * d / 2) := by
  obtain ⟨X, Y, h₁, h₂, b, rfl⟩ := h
  exact cap (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₂ b

/-- The geometric content of the two-level argument. Time is measured
in units dt / (1/2 + tan θ). The last inequality is the chord bound
integrated up to any ceiling x on the perimeter already spent. -/
structure Path (d k : ℕ) (z : PointData) where
  spent : ℝ → ℝ
  time : ℝ → ℝ
  total : z.A ≤ budget d
  smaller : d = 9 → SmallerRadius d z.A
  start : spent (levels d).r = 0
  cts : ContinuousOn spent (Icc (levels d).r (levels d).u)
  mono : MonotoneOn spent (Icc (levels d).r (levels d).u)
  finish : spent (levels d).u ≤ budget d - z.A
  elapsed : duration (levels d) ≤ time (levels d).u - time (levels d).r
  clock : MonotoneOn time (Icc (levels d).r (levels d).u)
  bound : ∀ q a b x, (levels d).r ≤ a → a ≤ b → b ≤ (levels d).u → spent b ≤ x →
    chord d k z q * (time b - time a) ≤ z.G *
      (cost d z q x * (time b - time a) + q.h * (spent b - spent a))

/-- The checker can use a different trial at each right endpoint. It
certifies a strict inequality before division, even for zero G. -/
def Rates (d : ℕ) (k₀ : ℝ) : Prop :=
  ∀ z : PointData, z.A ≤ budget d → (d = 9 → z.A ≤ 0.8853 * (4.375 * d / 2)) →
    ∃ (n : ℕ) (w : ℝ) (rate : ℕ → ℝ), 0 < n ∧ 0 ≤ w ∧
      budget d - z.A ≤ n * w ∧
      (∑ i ∈ Finset.range n, w / rate i) < duration (levels d) ∧
      ∀ i < n, 0 < rate i ∧ ∃ q : Trial,
        z.G * (cost d z q ((i + 1 : ℝ) * w) + q.h * rate i) < chord d k₀ z q

theorem no_path {d k : ℕ} {k₀ : ℝ} (test : Rates d k₀) (le : k₀ ≤ k)
    {z : PointData} (p : Path d k z) : False := by
  obtain ⟨n, w, rate, hn, hw, room, sum, checked⟩ :=
    test z p.total (fun h => (p.smaller h).bound)
  have ru : (levels d).r ≤ (levels d).u := by unfold levels; split_ifs <;> norm_num
  apply sum.not_ge
  refine p.elapsed.trans (right_sum ru hw p.start p.cts p.mono rate
    (fun i hi => (checked i hi).1) ?_ (p.finish.trans room) hn)
  intro i hi a b ra ab bu bx
  obtain ⟨pos, q, strict⟩ := checked i hi
  have dt := sub_nonneg.mpr (p.clock ⟨ra, ab.trans bu⟩ ⟨ra.trans ab, bu⟩ ab)
  have dx := sub_nonneg.mpr (p.mono ⟨ra, ab.trans bu⟩ ⟨ra.trans ab, bu⟩ ab)
  rcases eq_or_lt_of_le dt with zero | hp
  · rw [← zero, mul_zero]
    exact dx
  have h := (mul_lt_mul_of_pos_right
    (strict.trans_le (chord_mono z q le)) hp).trans_le (p.bound q a b _ ra ab bu bx)
  have g : 0 ≤ z.G := sub_nonneg.mpr z.le
  by_contra! bad
  have := mul_nonneg g (mul_nonneg q.pos.le (sub_nonneg.mpr bad.le))
  linarith only [h, this]

end SquarePacking.Deficiency.Effective
