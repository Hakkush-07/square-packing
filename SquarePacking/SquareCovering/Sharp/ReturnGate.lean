module

public import SquarePacking.SquareCovering.Sharp.ReturnPrice
public import SquarePacking.WastedSpace.SharpWaste.Spans.Span
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cutoffs at the two ends and sign masks at the high physical point -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Spans
open scoped Interval

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s r a p H K W B : ℝ}
    {F : TransverseFlow (TransportDirection.horizontal.sectionVelocity (speed t L δ)) s}
    {D : ℝ → ℝ} {I : Finset ℤ} {ends : Bool → ℝ} {S : Set ℝ} {right : Bool}
    {w : ℝ → ℝ} {J Δ T η A ε σ ρ : ℝ}
variable (data : SpanSample F r D ends I a p H K W B S w J Δ T η A ε σ ρ)
variable {b E : ℝ}

def endStrips (a b : ℝ) :=
  Icc (min a b) (min a b + 10) ∪ Icc (max a b - 10) (max a b)

theorem end_strips (a b : ℝ) :
    MeasurableSet (endStrips a b) ∧ volume (endStrips a b) ≤ ENNReal.ofReal 20 := by
  refine ⟨measurableSet_Icc.union measurableSet_Icc, (measure_union_le ..).trans ?_⟩
  rw [Real.volume_Icc, Real.volume_Icc, add_sub_cancel_left, sub_sub_cancel,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem OuterEnd.gate (out : OuterEnd t L b right) (ha : a ∈ Icc 0 L) :
    ∃ χ, Gate χ ∧ (∀ x ∉ Ioo (min a b) (max a b), χ x = 0) ∧
      ∀ x ∈ uIcc a b, x ∉ endStrips a b → x ∈ Icc 0 L ∧ χ x = 1 := by
  have h := out.range
  have room : 2 * 1 ≤ max a b - min a b := by
    split at h <;> linarith [ha.1, ha.2, h.1, h.2, min_le_left a b,
      min_le_right a b, le_max_left a b, le_max_right a b]
  obtain ⟨χ, g, ext, core⟩ := span_gate (by norm_num) room
  refine ⟨χ, g, ext, ?_⟩
  intro u hu no
  have left : min a b + 10 < u := lt_of_not_ge fun h => no (.inl ⟨hu.1, h⟩)
  have right : u < max a b - 10 := lt_of_not_ge fun h => no (.inr ⟨h, hu.2⟩)
  have l : -10 ≤ min a b := (out.sub ha (left_mem_Icc.mpr min_le_max)).1
  have r : max a b ≤ L + 10 := (out.sub ha (right_mem_Icc.mpr min_le_max)).2
  exact ⟨⟨by linarith, by linarith⟩, core u ⟨by linarith, by linarith⟩⟩

include data in
theorem SpanSample.mask_step (j : Bool) (cost : (∫ y, D y) ≤ E) (room : p + 2 * E < J)
    {z : Point} (ht : z.1 ∈ uIcc a (ends j)) (hy : z.2 ∈ S) :
    let f := column t L δ a
    let u := (flight F a (partner f j p) z).2
    let v := (flight F a id z).2
    let q := stepSize .vertical j p
    (mask η f u = 1 ∧ |v - (u + -q)| ≤ B) ∨ (mask η (-f) u = 1 ∧ |v - (u + - -q)| ≤ B) := by
  intro f u v q
  let y := partner f j p z.2
  have d : |y - z.2| = p := partner_step _ _ data.pp _
  have outer := (data.out j).sub data.ha
  have h : |u - v - (y - z.2)| ≤ B := data.spacing _ hy _ d _ (outer ht)
  have shift (v) (hv : v ∈ Icc s r) :=
    abs_le.mp ((data.cost.shift data.hp data.hs data.cv hv (F.label (y, a))).trans cost)
  have lo := shift a (data.reach (outer left_mem_uIcc))
  rw [F.position_label (y, a)] at lo
  have hi := shift _ (data.reach (outer ht))
  have near : |u - z.2| ≤ J := by
    change |F.position z.1 (F.label (y, a)) - z.2| ≤ J
    exact abs_le.mpr ⟨by linarith [lo.2, hi.1, (abs_le.mp d.le).1],
      by linarith [lo.1, hi.2, (abs_le.mp d.le).2]⟩
  have m := data.line.plateau one_pos data.ph hy near
  simp only [one_pow, div_one] at m
  rcases m with ⟨n, r⟩|⟨n, r⟩
  · refine .inl ⟨r, ?_⟩
    rw [show y = z.2 + q from ite_eq_left n] at h
    rwa [show v - (u + -q) = -(u - v - (z.2 + q - z.2)) by ring, abs_neg]
  refine .inr ⟨r, ?_⟩
  rw [show y = z.2 + -q from ite_eq_right n.not_ge] at h
  rwa [show v - (u + - -q) = -(u - v - (z.2 + -q - z.2)) by ring, abs_neg]

end SquarePacking.SquareCovering.Sharp
