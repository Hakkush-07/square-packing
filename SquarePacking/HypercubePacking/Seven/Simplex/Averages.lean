module

public import SquarePacking.HypercubePacking.Seven.Simplex.Barycentric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Error estimates for averaging over a simplex

The estimates use only the extrema of the sampled values. Zero weights and
repeated vertices are allowed, including a constant zero coordinate.
-/

@[expose] public section
noncomputable section

open Finset Real
namespace SquarePacking.HypercubePacking.Seven

/-- Range of the values at the vertices. -/
def spread (f : Vec) : ℝ := univ.sup' univ_nonempty f - univ.inf' univ_nonempty f

theorem spread_nonneg (f : Vec) : 0 ≤ spread f :=
  sub_nonneg.mpr ((inf'_le f (mem_univ 0)).trans (le_sup' f (mem_univ 0)))

/-- Twice the largest gap between the square root and its chord.
If every sample is zero then Lean's division by zero gives zero. -/
def gap (f : Vec) : ℝ :=
  let r : Vec := fun i => √(f i)
  let u := univ.sup' univ_nonempty r
  let l := univ.inf' univ_nonempty r
  (u - l) ^ 2 / (2 * (u + l))

theorem gap_nonneg (f : Vec) : 0 ≤ gap f := by
  let r : Vec := fun i => √(f i)
  have hl : 0 ≤ univ.inf' univ_nonempty r := le_inf' _ _ fun _ _ => sqrt_nonneg _
  have hu : 0 ≤ univ.sup' univ_nonempty r := (sqrt_nonneg _).trans (le_sup' r (mem_univ 0))
  exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (add_nonneg hu hl))

private def centered (W : Weights) (f : Vec) : Vec :=
  fun i => √(W.w i) * (f i - W.avg f)

private theorem centered_prod (W : Weights) (f g : Vec) :
    ∑ i, centered W f i * centered W g i =
      W.avg (fun i => f i * g i) - W.avg f * W.avg g := by
  calc
    _ = W.avg (fun i => f i * g i - W.avg f * g i - W.avg g * f i + W.avg f * W.avg g) := by
      apply sum_congr rfl
      intro i _
      rw [centered, centered, mul_mul_mul_comm, mul_self_sqrt (W.nonneg i)]
      ring
    _ = _ := by rw [W.add, W.sub, W.sub, W.mul, W.mul, W.const]; ring

/-- Average the bound (f - l)(u - f) ≥ 0 and complete the square in the mean. -/
private theorem variance (W : Weights) (f : Vec) :
    ∑ i, centered W f i ^ 2 ≤ spread f ^ 2 / 4 := by
  let u := univ.sup' univ_nonempty f
  let l := univ.inf' univ_nonempty f
  have h : W.avg (fun i => f i * f i) ≤ W.avg (fun i => (u + l) * f i - l * u) := by
    apply W.mono
    intro i
    have hlo : l ≤ f i := inf'_le _ (mem_univ i)
    have hhi : f i ≤ u := le_sup' _ (mem_univ i)
    linarith only [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
  rw [W.sub, W.mul, W.const] at h
  simp only [sq, centered_prod]
  change _ ≤ (u - l) * (u - l) / 4
  linarith only [h, sq_nonneg (u + l - 2 * W.avg f)]

/-- Cauchy–Schwarz for the centered vectors bounds the error in a product. -/
theorem covariance (w f g : Vec) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    |(∑ i, w i * (f i * g i)) - (∑ i, w i * f i) * (∑ i, w i * g i)| ≤
      spread f * spread g / 4 := by
  let W : Weights := ⟨w, hw, hs⟩
  have h := sum_mul_sq_le_sq_mul_sq univ (centered W f) (centered W g)
  rw [centered_prod] at h
  refine abs_le_of_sq_le_sq (h.trans ?_) (div_nonneg
    (mul_nonneg (spread_nonneg f) (spread_nonneg g)) (by norm_num))
  refine (mul_le_mul (variance W f) (variance W g)
    (sum_nonneg fun i _ => sq_nonneg _) (by positivity)).trans_eq ?_
  ring

/-- Average the chord inequality before maximizing the resulting quadratic
in the square root of the mean. -/
theorem sqrt_gap (w f : Vec) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hf : ∀ i, 0 ≤ f i) :
    2 * (√(∑ i, w i * f i) - ∑ i, w i * √(f i)) ≤ gap f := by
  let W : Weights := ⟨w, hw, hs⟩
  let r : Vec := fun i => √(f i)
  let u := univ.sup' univ_nonempty r
  let l := univ.inf' univ_nonempty r
  have hl : 0 ≤ l := le_inf' _ _ fun _ _ => sqrt_nonneg _
  have hu : 0 ≤ u := (sqrt_nonneg _).trans (le_sup' r (mem_univ 0))
  have chord : W.avg (fun i => f i + l * u) ≤ W.avg (fun i => (u + l) * r i) := by
    apply W.mono
    intro i
    have hlo : l ≤ r i := inf'_le _ (mem_univ i)
    have hhi : r i ≤ u := le_sup' _ (mem_univ i)
    have hsq : r i ^ 2 = f i := sq_sqrt (hf i)
    linarith only [hsq, mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
  rw [W.add, W.const, W.mul] at chord
  change 2 * (√(W.avg f) - W.avg r) ≤ (u - l) ^ 2 / (2 * (u + l))
  have hm : 0 ≤ W.avg f := W.lower hf
  rcases (add_nonneg hu hl).eq_or_lt with h | h
  · rw [← h, zero_mul] at chord
    have hz : W.avg f = 0 := by linarith only [hm, chord, mul_nonneg hl hu]
    have hr : 0 ≤ W.avg r := W.lower fun _ => sqrt_nonneg _
    rw [hz, sqrt_zero, ← h, mul_zero, div_zero]
    linarith only [hr]
  · apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) h)).mpr
    linarith only [chord, sq_sqrt hm, sq_nonneg (u + l - 2 * √(W.avg f))]

end SquarePacking.HypercubePacking.Seven
