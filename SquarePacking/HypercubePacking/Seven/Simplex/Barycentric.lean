module

public import SquarePacking.HypercubePacking.Seven.Bounds
public import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Averages over the seven vertices of a simplex -/

@[expose] public section
noncomputable section
open Finset Real
namespace SquarePacking.HypercubePacking.Seven

abbrev Vertices := Axis → Vec

structure Weights where
  w : Vec
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

namespace Weights
variable (W : Weights)

def avg (f : Vec) := ∑ i, W.w i * f i

def point (v : Vertices) : Vec := fun k => W.avg (fun i => v i k)

theorem const (a : ℝ) : W.avg (fun _ => a) = a := by
  rw [avg, ← sum_mul, W.total, one_mul]

theorem mono {f g : Vec} (h : ∀ i, f i ≤ g i) : W.avg f ≤ W.avg g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (W.nonneg i)

theorem lower {f : Vec} {a : ℝ} (h : ∀ i, a ≤ f i) : a ≤ W.avg f :=
  (W.const a).symm.le.trans (W.mono h)

theorem upper {f : Vec} {a : ℝ} (h : ∀ i, f i ≤ a) : W.avg f ≤ a :=
  (W.mono h).trans_eq (W.const a)

theorem add (f g : Vec) : W.avg (fun j => f j + g j) = W.avg f + W.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem sub (f g : Vec) : W.avg (fun j => f j - g j) = W.avg f - W.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem mul (a : ℝ) (f : Vec) : W.avg (fun j => a * f j) = a * W.avg f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem sum {α : Type} (s : Finset α) (f : Axis → α → ℝ) :
    W.avg (fun j => ∑ i ∈ s, f j i) = ∑ i ∈ s, W.avg (fun j => f j i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem of_mem {v : Vertices} {p : Vec} (hp : p ∈ convexHull ℝ (Set.range v)) :
    ∃ W : Weights, p = W.point v := by
  rw [convexHull_range_eq_exists_affineCombination] at hp
  obtain ⟨s, w, hw, hs, rfl⟩ := hp
  let a i := if i ∈ s then w i else 0
  have ha : ∀ i, 0 ≤ a i := by
    intro i
    unfold a
    split
    · exact hw i ‹_›
    · exact le_rfl
  have he : ∑ i, a i = 1 := by simpa [a, ← sum_filter] using hs
  refine ⟨⟨a, ha, he⟩, ?_⟩
  rw [affineCombination_eq_linear_combination _ _ _ hs]
  funext k
  simp [point, avg, a, ite_mul]

end Weights
end SquarePacking.HypercubePacking.Seven
