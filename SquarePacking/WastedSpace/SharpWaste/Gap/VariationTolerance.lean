module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ChainVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Quantitative tolerances for the discrete variation bound -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real

/-- T is the reference time in return widths. The flux E, the
exceptional width H and the reading error τ are in physical units. -/
structure VariationScale (p S x η H τ E ε noise b T ρ : ℝ) : Prop where
  positive : 0 < T
  mesh : 0 < ε
  fine : ε ≤ ρ
  small : ρ ≤ 1 / 100
  slack : 100 * ρ ≤ b ^ 3
  height : (1 - cos p) * (S * x ^ 24) ≤ (1 + ρ) * T
  width : (1 - cos p) * H ≤ ρ * T
  charge : (1 - cos p) * (η * x ^ 24) ≤ ρ * T
  flux : (1 - cos p) * E ≤ ρ * T
  correction : (1 - cos p) * widthSlack τ H (4 * p) ≤ ρ * ε
  reading : (1 - cos p) * τ ≤ ρ * ε
  clock : noise ≤ ρ * ε

variable {p S x η H τ E ε noise b T ρ : ℝ} {m k : ℕ}

/-- Explicit finite bounds before passage to either limit. -/
theorem VariationScale.allowances (a : VariationScale p S x η H τ E ε noise b T ρ)
    (steps : m * ε ≤ 2 * T) (time : T - 3 * (ρ * T) ≤ k * ε) :
    T - b ^ 3 * T ≤ k * ε ∧
    variationBound p S x η τ H E ε noise m k ≤ T + b ^ 3 * T ∧
    (1 - cos p) * chainError τ H p E m + m * noise ≤ b ^ 3 * T := by
  have nt := a.positive.le
  have nr := a.mesh.le.trans a.fine
  have pr := mul_nonneg nr nt
  have lim := mul_le_mul_of_nonneg_right a.slack nt
  have count {z : ℝ} (h : z ≤ ρ * ε) : m * z ≤ 2 * (ρ * T) := by
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_left steps nr]
  let q := 1 - cos p
  have cap : q * chainCap S x η τ E m ≤ 4 * T + 73 * (ρ * T) := by
    unfold chainCap q
    linarith only [a.height,a.charge,count a.reading,a.flux]
  have err : q * chainError τ H p E m ≤ 5 * (ρ * T) := by
    unfold chainError q
    linarith only [count a.correction,a.flux]
  have cost : 2 * ε * (q * chainCap S x η τ E m) ≤ 10 * (ρ * T) := by
    have total : q * chainCap S x η τ E m ≤ 5 * T := by
      linarith only [cap,mul_le_mul_of_nonneg_right a.small nt,nt]
    linarith only [mul_le_mul_of_nonneg_left total a.mesh.le,mul_le_mul_of_nonneg_right a.fine nt]
  refine ⟨by linarith only [lim,pr,time],?_,by linarith only [err,count a.clock,pr,lim]⟩
  unfold variationBound shareBound
  linarith only [cap,cost,a.width,count a.clock,err,pr,time,lim]

end SquarePacking.WastedSpace.SharpWaste.Gap
