module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Sampling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A finite bound on how much initial phase can disappear
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter

/-- Integrate over the selected anchors, with all lengths divided by w.
No smallness hypothesis or sharp-sequence assumption occurs here. -/
theorem swept_cost {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {δ : ℝ} (before err : α → ℝ)
    (ib : Integrable (fun x => min δ (before x)) μ) (ie : Integrable err μ)
    (localTest : ∀ᵐ x ∂μ, δ / 12 ≤ min δ (before x) + err x) :
    δ / 12 * μ.real univ ≤ (∫ x, min δ (before x) ∂μ) + ∫ x, err x ∂μ := by
  have h := integral_mono_ae (integrable_const (μ := μ) (δ / 12)) (ib.add ie) localTest
  rw [integral_const,smul_eq_mul, mul_comm] at h
  exact h.trans_eq (integral_add ib ie)

/-- A phase integral on consecutive sections. Each lost anchor is
charged once. Lengths of boundary buffers are counted before clipping,
and the transport errors are counted after clipping. -/
structure Balance where
  n : ℕ
  value : ℕ → ℝ
  debit : ℕ → ℝ
  buffer : ℕ → ℝ
  drift : ℕ → ℝ
  last : 0 ≤ value n

namespace Balance

variable (f : Balance)

def total (u : ℕ → ℝ) := ∑ i ∈ Finset.range f.n, u i

def Transition (δ : ℝ) : Prop :=
  ∀ i < f.n, f.value (i+1) - f.value i + f.debit i ≤ δ * f.buffer i + f.drift i

theorem telescope {δ : ℝ} (h : f.Transition δ) :
    f.total f.debit ≤ f.value 0 + δ * f.total f.buffer + f.total f.drift := by
  have g := Finset.sum_le_sum (s := Finset.range f.n)
    (fun i hi => h i (Finset.mem_range.mp hi))
  rw [Finset.sum_add_distrib,Finset.sum_range_sub,Finset.sum_add_distrib,← Finset.mul_sum] at g
  unfold total
  linarith only [g,f.last]

end Balance

/-- Consequence of the block and step accounting. The first term in the
buffer is the two ends of each block or gap. Then come the cuts at
nonzero steps, backward trims and new arrivals in reset blocks.
K absorbs fixed multiplicities, independently of the mesh. -/
theorem phase_budget {b ε T K : ℝ} (m : Mesh b T ε) (f : Balance)
    (pb : 0 < b) (sb : b ≤ 1) (pt : 0 < T)
    (pe : 0 ≤ ε) (se : ε ≤ 1 / 2) (fine : ε ≤ b ^ 3) (pk : 1 ≤ K)
    (blocks : b * f.n ≤ 2 * T) (start : f.value 0 ≤ b ^ 3 * T)
    (flow : f.Transition (b ^ 2))
    (buffer : f.total f.buffer ≤ K *
      (b ^ 2 * (f.n + (m.jumps.card : ℝ)) + b * m.jumps.card + m.resetGain))
    (drift : f.total f.drift ≤ K * (m.exceptional + b ^ 3 * T)) :
    f.total f.debit ≤ 51 * K * b ^ 3 * T := by
  have nk := zero_le_one.trans pk
  obtain ⟨bad,jumps,gain⟩ := m.estimates pb sb pt pe se fine
  have a : b ^ 2 * (f.n + (m.jumps.card : ℝ)) + b * m.jumps.card + m.resetGain ≤
      41 * b * T := by
    have bs := mul_le_mul_of_nonneg_left blocks pb.le
    have js := mul_le_mul_of_nonneg_left jumps pb.le
    have j' := mul_le_mul_of_nonneg_left jumps (sq_nonneg b)
    have u := mul_le_mul_of_nonneg_left sb (show 0 ≤ b * T by positivity)
    linarith only [bs,js,j',gain,u]
  have bnd := mul_le_mul_of_nonneg_left (buffer.trans (mul_le_mul_of_nonneg_left a nk))
    (sq_nonneg b)
  have d := mul_le_mul_of_nonneg_left bad nk
  have k := mul_le_mul_of_nonneg_right pk (show 0 ≤ b ^ 3 * T by positivity)
  linarith only [f.telescope flow,bnd,drift,d,k,start]

end SquarePacking.WastedSpace.SharpWaste.Gap
