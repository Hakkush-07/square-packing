module

public import SquarePacking.HypercubePacking.Seven.Simplex.Averages
public import SquarePacking.HypercubePacking.Seven.Simplex.Values
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # From vertex values to the entire simplex

The errors depend only on the seven vertices. The spectral estimate works
with a fixed set of marked pairs throughout a simplex. The verifier can use
a different set of minimizing pairs at each vertex to bound it from below.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace SquarePacking.HypercubePacking.Seven

/-- The domains used by the interpolation lemmas. -/
structure Valid (v : Vertices) : Prop where
  nonneg : ∀ j i, 0 ≤ v j i
  first : ∀ j, v j 0 ∈ Set.Icc (1 / 7 : ℝ) (5 / 6)

def productError (v : Vertices) :=
  ∑ a ∈ pairs, spread (fun j => v j a.1) * spread (fun j => v j a.2) / 4

def spectralError (v : Vertices) :=
  gap (fun j => v j 0) +
    (1 - √2 / 2) * (∑ i ∈ univ.erase (0 : Axis), gap (fun j => v j i)) +
    productError v + √2 * (spread (fun j => alpha (v j 0)) * spread (fun j => moment (v j)) / 4)

def pairError (v : Vertices) :=
  ∑ a ∈ pairs, spread (fun j => v j a.1 + v j a.2) *
    spread (fun j => pairRoot (v j a.1) (v j a.2)) / 4

def quadraticError (v : Vertices) :=
  1011 / 1000 * (∑ i, gap (fun j => v j i)) + 2 * pairError v

namespace Weights

variable (W : Weights) {v : Vertices}

private theorem cov (f g : Vec) :
    |W.avg (fun j => f j * g j) - W.avg f * W.avg g| ≤ spread f * spread g / 4 :=
  covariance W.w f g W.nonneg W.total

private theorem roots_gap (hv : Valid v) (s : Finset Axis) :
    2 * ((∑ i ∈ s, √(W.point v i)) - W.avg (fun j => ∑ i ∈ s, √(v j i))) ≤
      ∑ i ∈ s, gap (fun j => v j i) := by
  rw [W.sum, ← sum_sub_distrib, mul_sum]
  exact sum_le_sum fun i _ => sqrt_gap W.w (fun j => v j i) W.nonneg W.total
    (fun j => hv.nonneg j i)

private theorem prod_gap (v : Vertices) (M : Finset (Axis × Axis)) :
    W.avg (fun j => remainder M (v j)) - remainder M (W.point v) ≤ productError v := by
  unfold remainder productError
  rw [W.sum, ← sum_sub_distrib]
  refine sum_le_sum fun a _ => ?_
  by_cases h : a ∈ M ∨ a.swap ∈ M
  · simp only [ite_eq_left h, W.const, sub_zero]
    exact div_nonneg (mul_nonneg (spread_nonneg _) (spread_nonneg _)) (by norm_num)
  · simp only [ite_eq_right h]
    exact (abs_le.mp (W.cov (fun j => v j a.1) (fun j => v j a.2))).2

private theorem alpha_gap (hv : Valid v) :
    alpha (W.point v 0) * moment (W.point v) - W.avg (fun j => alpha (v j 0) * moment (v j)) ≤
      spread (fun j => alpha (v j 0)) * spread (fun j => moment (v j)) / 4 := by
  have ha : alpha (W.point v 0) ≤ W.avg (fun j => alpha (v j 0)) :=
    alpha_jensen W.nonneg W.total _ hv.first
  have hm : moment (W.point v) ≤ W.avg (fun j => moment (v j)) := by
    unfold moment
    rw [W.sum]
    exact sum_le_sum fun i _ => moment_jensen W.nonneg W.total
      (fun j => v j i) (fun j => hv.nonneg j i)
  have hn : 0 ≤ moment (W.point v) :=
    sum_nonneg fun i _ => mul_nonneg (W.lower fun j => hv.nonneg j i) (sqrt_nonneg _)
  have hp : 0 ≤ W.avg (fun j => alpha (v j 0)) :=
    W.lower fun j => zero_le_one.trans (one_le_alpha (hv.first j))
  have hc := (abs_le.mp (W.cov (fun j => alpha (v j 0)) (fun j => moment (v j)))).1
  linarith only [hc, mul_le_mul ha hm hn hp]

/-- Lower bound for Q at an arbitrary barycentric combination of the vertices. -/
theorem spectral_interpolation (hv : Valid v) (M : Finset (Axis × Axis)) :
    W.avg (fun j => Q M (v j)) - spectralError v ≤ Q M (W.point v) := by
  have h₀ : 2 * (√(W.point v 0) - W.avg (fun j => √(v j 0))) ≤ gap (fun j => v j 0) :=
    sqrt_gap W.w _ W.nonneg W.total (fun j => hv.nonneg j 0)
  have h₁ := W.roots_gap hv (univ.erase 0)
  have h₂ : W.avg (fun j => √(v j 0) * √(1 - v j 0)) ≤
      √(W.point v 0) * √(1 - W.point v 0) := by
    exact arc_jensen W.nonneg W.total (fun j => v j 0) fun j =>
      ⟨hv.nonneg j 0, (hv.first j).2.trans (by norm_num)⟩
  have hr : √2 ≤ 2 := sqrt_le_iff.mpr (by norm_num)
  unfold Q spectralError
  rw [W.add, W.sub, W.add, W.sub, W.sub, W.const, W.mul, W.mul, W.mul, W.mul]
  linarith only [h₀, mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_left h₂ (sqrt_nonneg (12 / 7)),
    W.prod_gap v M, mul_le_mul_of_nonneg_left (W.alpha_gap hv) (sqrt_nonneg 2)]

private theorem pair_gap (hv : Valid v) :
    W.avg (fun j => ∑ a ∈ pairs, (v j a.1 + v j a.2) * pairRoot (v j a.1) (v j a.2)) -
      (∑ a ∈ pairs, (W.point v a.1 + W.point v a.2) *
        pairRoot (W.point v a.1) (W.point v a.2)) ≤ pairError v := by
  rw [W.sum, ← sum_sub_distrib]
  refine sum_le_sum fun a _ => ?_
  have he := (abs_le.mp (W.cov (fun j => v j a.1 + v j a.2)
    (fun j => pairRoot (v j a.1) (v j a.2)))).2
  rw [W.add] at he
  have hj : W.avg (fun j => pairRoot (v j a.1) (v j a.2)) ≤
      pairRoot (W.point v a.1) (W.point v a.2) :=
    pairRoot_jensen W.nonneg W.total _ _ (fun j => hv.nonneg j a.1) (fun j => hv.nonneg j a.2)
  have hn : 0 ≤ W.point v a.1 + W.point v a.2 :=
    add_nonneg (W.lower fun j => hv.nonneg j a.1) (W.lower fun j => hv.nonneg j a.2)
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hj hn) _).trans he

/-- Lower bound for G at an arbitrary barycentric combination of the vertices. -/
theorem quadratic_interpolation (hv : Valid v) :
    W.avg (fun j => G (v j)) - quadraticError v ≤ G (W.point v) := by
  unfold G quadraticError
  rw [W.sub, W.mul, W.mul, W.sub, W.const]
  linarith only [W.roots_gap hv univ, W.pair_gap hv]

end Weights
end SquarePacking.HypercubePacking.Seven
