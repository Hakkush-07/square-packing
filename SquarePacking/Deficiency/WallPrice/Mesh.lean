module

public import SquarePacking.Deficiency.WallPrice.Absorb
public import SquarePacking.Deficiency.WallPrice.Common
public import SquarePacking.Deficiency.WallPrice.Cutoffs
public import SquarePacking.Deficiency.WallPrice.Integral
public import SquarePacking.Deficiency.WallPrice.Strips
public import SquarePacking.Deficiency.WallPrice.Total
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Use a finite sample in both orders

The global costs have already been selected. Different meshes may
choose different subfamilies of strips and packing subsequences.
The only local bounds below are for finite intervals. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPrice

open WastedSpace.SharpWaste

open Filter Sampling
open scoped Topology

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {X : Type*} [LinearOrder X] {m : ℕ} {l r : ℕ → Option X}
    {u : α × ℝ → X → ℝ} {A Y L B ξ : ℝ}

/-- For each nonzero jump use the finite prices starting at any
cutoff admitting all the slope differences at that height. A sample
with zero cost at a height requires no interval estimates there. -/
theorem sample_mesh
    {h R s : ℕ → ℝ} (ph : ∀ i, 0 < h i) (shrink : Tendsto h atTop (𝓝 0))
    (pr : ∀ᶠ n in atTop, 0 < R n) (cut : Tendsto s atTop (𝓝 0))
    {total : ℕ → ℕ → ℝ≥0∞} {H : ℕ → ℝ≥0∞}
    (fixed : ∀ j, Tendsto (total j) atTop (𝓝 (H j))) (fin : liminf H atTop ≠ ∞)
    (pick : ℕ → ℕ) (later : Tendsto pick atTop atTop)
    (μ : ℕ → ℕ → Measure ℝ) [∀ j n, SFinite (μ j n)] (C : ℝ)
    (charge : ∀ j, ∀ᶠ n in atTop, μ j n univ ≤
      total j (pick n) + ENNReal.ofReal (s j * (10 + 1248 * C)))
    (hu : ∀ x ∈ columns m l ++ columns m r, Measurable (fun z => u z x))
    (localPrice : ∀ᵐ v : ℝ,
      let xs := columns m l ++ columns m r
      let cost := 4 * Real.sqrt 8 * ∑ a : α, jumps m l r (u (a, v))
      cost ≠ 0 → ∀ j, 3 * s j ≤ 1 →
        (∀ a : α, ∀ p ∈ 0 :: xs.map (u (a, v)), ∀ q ∈ 0 :: xs.map (u (a, v)), p ≠ q →
          (s j) ^ 2 ≤ |q - p| ∧ |q - p| * (s j) ^ 2 ≤ 1) →
        ∃ err : α → ℕ × ℕ → ℝ≥0∞,
          (∀ a, Tendsto (fun k : ℕ × ℕ => err a k / ENNReal.ofReal (R k.2 * h k.1))
            (atTop.curry atTop) (𝓝 0)) ∧
          ∀ᶠ i in atTop, ∀ᶠ n in atTop,
            ENNReal.ofReal ((1 - h i) * cost) * ENNReal.ofReal (h i) ≤
              μ j n (Icc (v - h i / 2) (v + h i / 2)) +
                (∑ a, ((xs.length : ℝ≥0∞) + 1) * err a (i, n)) / ENNReal.ofReal (R n))
    {v w : ℕ → ℕ → ℝ} {T : ℕ → ℝ} (ha : 0 < A) (hy : 0 < Y)
    (paid : ∀ᶠ k in atTop, A * (2 * (m / (m + 1 : ℝ)) - mean m (v k) - mean m (w k)) ≤ T k)
    (capCost : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, Y * T k ≤ L * B / 2 + ξ + δ) :
    let ν := (Measure.count : Measure α).prod (volume : Measure ℝ)
    (∀ i < m, Tendsto (fun k => v k i) atTop (𝓝 (value (energy ν u) (l i)))) →
    (∀ i < m, Tendsto (fun k => w k i) atTop (𝓝 (value (energy ν u) (r i)))) →
    (∀ x ∈ columns m l ++ columns m r, Integrable (fun z => u z x ^ 2) ν) →
    (∀ᵐ z ∂ν, Capped m A l (u z) ∧ Capped m A r (u z)) →
    Y * A * (2 * (m / (m + 1 : ℝ)) -
      A * Real.sqrt A * OpenList.coefficient * (liminf H atTop).toReal /
        (8 * Real.sqrt 8)) ≤ L * B / 2 + ξ := by
  intro ν left right iu caps
  have small : Tendsto (fun j => ENNReal.ofReal (s j * (10 + 1248 * C))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (cut.mul_const (10 + 1248 * C))
  have bound := sample_budget total H _ fixed small pick later (fun j n => μ j n univ) charge
  have mass := bound.trans_eq (ENNReal.ofReal_toReal fin).symm
  refine (wall_jumps hu μ h ph shrink ENNReal.toReal_nonneg mass ?_).elim
    (fun ij jump => mesh_limit ha hy paid capCost left right iu caps ij jump)
  filter_upwards [localPrice] with v price
  let xs := columns m l ++ columns m r
  let cost := 4 * Real.sqrt 8 * ∑ a : α, jumps m l r (u (a, v))
  by_cases empty : cost = 0
  · unfold cost at empty
    simp only [empty, mul_zero, ENNReal.ofReal_zero, zero_mul, zero_le, eventually_true,
      implies_true]
  filter_upwards [eventually_window xs (fun a => u (a, v)) cut] with j hj
  obtain ⟨err, negligible, finite⟩ := price empty j hj.1 hj.2
  exact absorb xs.length ph pr err negligible finite

end SquarePacking.Deficiency.WallPrice
