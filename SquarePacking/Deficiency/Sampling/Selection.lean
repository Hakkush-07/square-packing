module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Selecting sampled columns at the cap levels

Work with the length measure of one side of the split. A missing witness
contributes zero and adds no column. A selected column keeps its identity
even if its energy is zero or several caps use it.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.Deficiency.Sampling

variable {X : Type*}

/-- Read a column quantity in cap order, with zero at a skipped level. -/
def value (f : X → ℝ) : Option X → ℝ
  | none => 0
  | some x => f x

/-- There are m interior levels and the mesh has denominator m + 1. -/
def mean (m : ℕ) (v : ℕ → ℝ) := (∑ i ∈ Finset.range m, v i) / (m + 1 : ℝ)

variable [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- The phase tests needed on one side, after taking a periodic ramp. -/
def ArcTests (μ : Measure X) (θ : X → ℝ) (ε ρ p : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1,
    1 - t - 2 * ε ≤ ρ + p * μ.real {x | t < Int.fract (θ x) ∧ Int.fract (θ x) < 1 - ε}

/-- On a good column the nonnegative primitive is close to the phase
modulo one and bounded above by the energy, up to the two errors. -/
def Fit (θ q : X → ℝ) (B : Set X) (ε : ℝ) : Prop :=
  ∀ x ∉ B, ∃ w : ℝ, 0 ≤ w ∧ w ≤ q x + ε ∧
    ∃ m : ℤ, |Int.fract (θ x) - w - m| ≤ ε

/-- The arc stops short of one so a small nonnegative primitive cannot
reach it by wrapping backwards through zero. -/
theorem arc_energy {t θ w q ε : ℝ} (inside : t < θ ∧ θ < 1 - ε)
    (nw : 0 ≤ w) (upper : w ≤ q + ε) (near : ∃ m : ℤ, |θ - w - m| ≤ ε) :
    t - 2 * ε < q := by
  obtain ⟨m, hm⟩ := near
  have le : m ≤ 0 := by
    by_contra! pos
    have step : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m from pos)
    linarith [(abs_le.mp hm).1]
  have real_le : (m : ℝ) ≤ 0 := by exact_mod_cast le
  linarith [(abs_le.mp hm).2]

/-- For one cap, use (O20) with the threshold left after charging the
exceptions and the over-cap columns. A positive target forces a witness. -/
theorem sample_cap {a q θ : X → ℝ} {B : Set X} {ε ρ p : ℝ}
    (pe : 0 < ε) (nr : 0 ≤ ρ) (np : 0 ≤ p)
    (test : ArcTests μ θ ε ρ p) (good : Fit θ q B ε) (c : ℝ) :
    ∃ v : Option X, (∀ x, v = some x → x ∉ B ∧ a x ≤ c) ∧
      1 - 5 * ε - ρ - p * μ.real B - value q v ≤ p * μ.real {x | c < a x} := by
  let H := {x | c < a x}
  let t := 1 - 3 * ε - ρ - p * μ.real B - p * μ.real H
  by_cases need : 2 * ε < t
  · have hi : t ≤ 1 := by
      unfold t
      have bh : 0 ≤ p * μ.real B := by positivity
      have hh : 0 ≤ p * μ.real H := by positivity
      linarith
    let arc := {x | t < Int.fract (θ x) ∧ Int.fract (θ x) < 1 - ε}
    have hit : ¬arc ⊆ B ∪ H := by
      intro sub
      have size := (measureReal_mono (μ := μ) sub).trans (measureReal_union_le _ _)
      have pay : 1 - t - 2 * ε ≤ ρ + p * (μ.real B + μ.real H) :=
        (test t ⟨by linarith, hi⟩).trans (by gcongr)
      unfold t at pay
      linarith
    obtain ⟨x, inside, out⟩ := not_subset.mp hit
    have ok : x ∉ B := fun h => out (Or.inl h)
    have cap : a x ≤ c := le_of_not_gt (fun h => out (Or.inr h))
    obtain ⟨w, nw, upper, near⟩ := good x ok
    have energy : t - 2 * ε < q x := arc_energy inside nw upper near
    refine ⟨some x, fun y h => by cases h; exact ⟨ok, cap⟩, ?_⟩
    rw [value]
    change _ ≤ p * μ.real H
    unfold t at energy
    linarith
  · refine ⟨none, (fun _ h => by cases h), ?_⟩
    rw [value]
    change _ ≤ p * μ.real H
    unfold t at need
    linarith

/-- All the strictly exceeded levels on one side use at most its cap integral. -/
theorem level_budget {a : X → ℝ} (ma : Measurable a) (ia : Integrable a μ)
    (na : ∀ x, 0 ≤ a x) {w : ℝ} (pw : 0 ≤ w) (m : ℕ) :
    w * ∑ i ∈ Finset.range m, μ.real {x | (i + 1 : ℝ) * w < a x} ≤ ∫ x, a x ∂μ := by
  let S (i : ℕ) := {x | (i + 1 : ℝ) * w < a x}
  let f (i : ℕ) := (S i).indicator (fun _ => (1 : ℝ))
  have ms (i) : MeasurableSet (S i) := measurableSet_lt measurable_const ma
  have int (i) : Integrable (f i) μ := (integrable_const 1).indicator (ms i)
  have point (x : X) (j : ℕ) :
      w * ∑ i ∈ Finset.range j, f i x ≤ min (a x) (j * w) := by
    induction j with
    | zero => simp [na x]
    | succ j ih =>
      obtain ⟨u, v⟩ := le_min_iff.mp ih
      rw [Finset.sum_range_succ, mul_add, Nat.cast_succ, add_mul, one_mul]
      by_cases h : x ∈ S j
      · rw [show f j x = 1 from indicator_of_mem h _, mul_one]
        change (j + 1 : ℝ) * w < a x at h
        exact le_min (by linarith) (by linarith)
      · rw [show f j x = 0 from indicator_of_notMem h _, mul_zero, add_zero]
        exact le_min u (by linarith)
  have total (i) : (∫ x, f i x ∂μ) = μ.real (S i) := integral_indicator_one (ms i)
  have step := integral_mono
    ((integrable_finsetSum (Finset.range m) (fun i _ => int i)).const_mul w) ia
    (fun x => (point x m).trans (min_le_left _ _))
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => int i)] at step
  simp_rw [total] at step
  exact step

/-- A finite, one-sided form of (O22), in physical units. Set m = n - 1
and w = A / n. Repeated witnesses can be identified in spatial order. -/
theorem sample_mesh {a q θ : X → ℝ} {B : Set X} {ε ρ p w : ℝ}
    (ma : Measurable a) (ia : Integrable a μ) (na : ∀ x, 0 ≤ a x)
    (pe : 0 < ε) (nr : 0 ≤ ρ) (np : 0 ≤ p) (pw : 0 ≤ w)
    (test : ArcTests μ θ ε ρ p) (good : Fit θ q B ε) (m : ℕ) :
    ∃ v : ℕ → Option X, (∀ i < m, ∀ x, v i = some x → x ∉ B ∧ a x ≤ (i + 1 : ℝ) * w) ∧
      w * ∑ i ∈ Finset.range m, (1 - 5 * ε - ρ - p * μ.real B - value q (v i)) ≤
        p * ∫ x, a x ∂μ := by
  choose v choice bound using
    fun i : ℕ => sample_cap (a := a) pe nr np test good ((i + 1 : ℝ) * w)
  refine ⟨v, fun i _ => choice i, ?_⟩
  have paid := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.range m) (fun i _ => bound i)) pw
  rw [← Finset.mul_sum, mul_left_comm w p] at paid
  exact paid.trans (mul_le_mul_of_nonneg_left (level_budget ma ia na pw m) np)

end SquarePacking.Deficiency.Sampling
