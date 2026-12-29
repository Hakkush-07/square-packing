module

public import SquarePacking.Deficiency.WallSequence.Stable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local convergence on all sampled columns and strips -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open WastedSpace.SharpWaste
open Filter Spans WallAllocation LocalEstimates Sampling
open WallEndpoints (left right)

variable {c A T K : ℝ} {p : ℕ → Board c} {i : Fin 4} {l b : ℝ≥0∞} {h : ℕ → ℝ≥0∞}
    {m n t : ℕ} {u v : Fin m → Option (Fin n)}

def Board.d (q : Board c) := (q.E ^ (-1 / 3 : ℝ)) ^ 2

theorem Board.d_pos (q : Board c) : 0 < q.d := sq_pos_of_pos (Real.rpow_pos_of_pos q.positive _)

theorem Board.angle_le (q : Board c) : q.E ^ (-1 / 12 : ℝ) ≤ Real.pi / 8 := by
  have cut := q.angle
  unfold slopeCutoffAngle at cut
  linarith [Real.pi_pos]

theorem Board.field_continuous (q : Board c) (i : Fin 4) : Continuous (q.field i) :=
  ((field_regular (q.P.pinwheelCompletion_disjoint (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Real.rpow_pos_of_pos q.positive _) q.angle_le).1.comp
    (across (direction i)).physical.continuous).norm

namespace Stable

variable (s : Stable p i A T K t u v)

def base (j : ℕ) (a : Fin t) : ℝ :=
  ((s.labels j).cells a).val * (p j).radius

def trace (j : ℕ) (x : Fin n) :=
  traceLine (p j).P.pinwheelCompletion ((p j).E ^ (-1 / 12 : ℝ))
    (across (direction i)) ((s.labels j).x x)

def slope (j : ℕ) (a : Fin t) (x : Fin n) (y : ℝ) :=
  s.trace j x (s.base j a + (p j).radius * y) / (p j).d

theorem tested (j : ℕ) (x : Fin n) :
    Tested (p j) i (p j).radius K (s.α j) (s.sample j).G ((s.labels j).x x) :=
  ((s.sample j).tested _ ((s.labels j).mem x)).1

theorem exact_trace (j : ℕ) (x : Fin n) (z : ℝ) :
    (p j).field i ((s.labels j).x x, z) = |s.trace j x z| :=
  ((s.sample j).tested _ ((s.labels j).mem x)).2 z

theorem regular (j : ℕ) (x : Fin n) :
    ∃ w, RegularLine (s.trace j x) w (K * (p j).d) (p j).k := by
  obtain ⟨X, _, _, col⟩ := (s.tested j x).1
  exact col.regular

/-- The common, locally uniform approximation is needed at each
continuity height. Values off the reference strip are set to zero. -/
structure Fits (w : Fin t × ℝ → Fin n → ℝ) : Prop where
  meas : ∀ x, Measurable (fun z => w z x)
  size : ∀ z x, |w z x| ≤ K
  outside : ∀ z, z.2 ∉ Icc (0 : ℝ) 1 → ∀ x, w z x = 0
  pointwise : ∀ a x y, y ∈ Icc (0 : ℝ) 1 →
    Tendsto (fun j => s.slope j a x y) atTop (𝓝 (w (a, y) x))
  approx : ∀ᵐ y : ℝ, y ∈ Icc (0 : ℝ) 1 → ∀ (a : Fin t) (x : Fin n), ∀ ε > (0 : ℝ),
    ∃ r > (0 : ℝ), ∀ᶠ j in atTop, ∀ z, |z - y| ≤ r → |s.slope j a x z - w (a, y) x| ≤ ε

theorem profiles (pk : 0 < K) :
    ∃ k : ℕ → ℕ, ∃ hk : Tendsto k atTop atTop, ∃ w, (s.subseq hk).Fits w := by
  choose g hg using s.regular
  obtain ⟨k, f, mono, approx, bounds⟩ :=
    local_profile_limits (ι := Fin t × Fin n) (fun j z => s.base j z.1)
      (fun j => (p j).d_pos) (fun j => (p j).radius_pos.le) (fun j z => hg j z.2)
  let w := fun (z : Fin t × ℝ) (x : Fin n) => (Icc (0 : ℝ) 1).indicator (f (z.1, x)) z.2
  have eq (a : Fin t) (x : Fin n) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      w (a, y) x = f (a, x) y := indicator_of_mem hy _
  refine ⟨k, mono.tendsto_atTop, w, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    refine measurable_from_prod_countable_right fun a => ?_
    obtain ⟨r, z, hr, hz, add⟩ := (bounds (a, x)).1
    change Measurable ((Icc (0 : ℝ) 1).indicator (f (a, x)))
    rw [add]
    exact (hr.measurable.sub hz.measurable).indicator measurableSet_Icc
  · rintro ⟨a, y⟩ x
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · rw [eq a x y hy]
      exact (bounds (a, x)).2.1 y
    · simpa only [w, indicator_of_notMem hy, abs_zero] using pk.le
  · exact fun z hy x => indicator_of_notMem hy _
  · intro a x y hy
    rw [eq a x y hy]
    exact (bounds (a, x)).2.2.1 y
  · filter_upwards [approx] with y fit
    intro hy a x ε pe
    rw [eq a x y hy]
    exact fit (a, x) ε pe

end Stable

end SquarePacking.Deficiency.WallSequence
