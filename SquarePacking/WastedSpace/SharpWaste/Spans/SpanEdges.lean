module

public import SquarePacking.WastedSpace.SharpWaste.Spans.StripTransfer
public import SquarePacking.WastedSpace.SharpWaste.Spans.PaidDrops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A return gate and its two edge intervals

The outer times are five units past the board. Discarding the
first and last five time units also covers a short span.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

def edges (l r : ℝ) := Icc l (l+5) ∪ Icc (r-5) r

theorem edges_small (l r : ℝ) :
    MeasurableSet (edges l r) ∧ volume (edges l r) ≤ ENNReal.ofReal 10 := by
  refine ⟨measurableSet_Icc.union measurableSet_Icc,(measure_union_le _ _).trans ?_⟩
  rw [Real.volume_Icc,Real.volume_Icc,add_sub_cancel_left,sub_sub_cancel,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

structure SpanGate (L y : ℝ) (right : Bool) (χ : ℝ → ℝ) : Prop extends Gate χ where
  outside : ∀ x ∉ Ioo (min y (remote L right)) (max y (remote L right)), χ x = 0
  core : ∀ x ∈ spanInterval L y right,
    x ∉ edges (min y (remote L right)) (max y (remote L right)) → x ∈ Icc 0 L ∧ χ x = 1

theorem choose_gate {L y : ℝ} (hy : y ∈ Icc 0 L) (right : Bool) :
    ∃ χ, SpanGate L y right χ := by
  let l := min y (remote L right)
  let r := max y (remote L right)
  have a : -5 ≤ l ∧ r ≤ L + 5 ∧ 2 * 1 ≤ r - l := by
    have p := hy.1
    have q := hy.2
    cases right
    · simp only [l,r,remote,Bool.false_eq_true,↓reduceIte,min_eq_right (show -5 ≤ y by linarith),
        max_eq_left (show -5 ≤ y by linarith)]
      exact ⟨le_rfl,by linarith,by linarith⟩
    simp only [l,r,remote,↓reduceIte,min_eq_left (show y ≤ L+5 by linarith),
      max_eq_right (show y ≤ L+5 by linarith)]
    exact ⟨by linarith,le_rfl,by linarith⟩
  obtain ⟨χ,c,out,core⟩ := span_gate (by norm_num : (0 : ℝ) < 1) a.2.2
  refine ⟨χ,c,out,?_⟩
  intro t ht free
  have left : l + 5 < t := lt_of_not_ge fun h => free (.inl ⟨ht.1,h⟩)
  have right : t < r - 5 := lt_of_not_ge fun h => free (.inr ⟨h,ht.2⟩)
  exact ⟨⟨by linarith [a.1],by linarith [a.2.1]⟩,core t ⟨by linarith,by linarith⟩⟩

open Charging

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z}
    {x p y a b T η ε σ H B : ℝ} {u g w cost : ℝ → ℝ} {S G : Set ℝ}
    (c : ComparisonLine f u g w cost S G x y a b T η ε σ p H)


namespace ComparisonLine

include c

theorem partner_inside (right : Bool) {z : Point} (hz : z.2 ∈ G) :
    (flight f.flow y (second d u right p) z).2 ∈ Icc 0 L := by
  have hv := (c.launch right).step _ hz
  have moved : |second d u right p z.2 - z.2| ≤ p := by
    rcases hv with h|h
    · exact h.le
    rw [h,sub_self,abs_zero]
    exact c.step.le
  obtain ⟨a,b⟩ := abs_le.mp (c.paths.near c.buffer c.upper moved z.1)
  have h := c.line.inside (c.paths.subset hz)
  change move f.flow y z.1 (second d u right p z.2) ∈ Icc 0 L
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem mask_step (right : Bool) {z : Point}
    (ht : z.1 ∈ spanInterval L y right) (hz : z.2 ∈ G) :
    let t := (flight f.flow y (second d u right p) z).2
    let v := (flight f.flow y id z).2
    let q := stepSize (across d) right p
    (mask (η / x ^ 12) u t = 1 ∧ |v - (t + -q)| ≤ 2 * (p / x)) ∨
    (mask (η / x ^ 12) (-u) t = 1 ∧ |v - (t + - -q)| ≤ 2 * (p / x)) := by
  intro t v q
  have h := (c.paths.spacing (c.launch right) c.sample c.step (by linarith [c.large])
    (z := z) (c.room right ht) hz).1
  have e : |second d u right p z.2 - z.2| ≤ p := by
    rcases (c.launch right).step _ hz with k|k
    · exact k.le
    rw [k,sub_self,abs_zero]
    exact c.step.le
  change |t - v - (second d u right p z.2 - z.2)| ≤ _ at h
  rcases c.paths.at_plateau c.line c.angle c.large c.buffer c.upper hz e z.1 with ⟨n,r⟩|⟨n,r⟩
  · refine .inl ⟨r,?_⟩
    rw [show second d u right p z.2 = z.2 + q from ite_eq_left n] at h
    rwa [show v - (t + -q) = -(t - v - (z.2 + q - z.2)) by ring,abs_neg]
  refine .inr ⟨r,?_⟩
  rw [show second d u right p z.2 = z.2 + -q from ite_eq_right n.not_ge] at h
  rwa [show v - (t + - -q) = -(t - v - (z.2 + -q - z.2)) by ring,abs_neg]

end ComparisonLine

end SquarePacking.WastedSpace.SharpWaste.Spans
