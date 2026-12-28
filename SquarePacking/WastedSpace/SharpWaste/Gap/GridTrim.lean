module

public import SquarePacking.WastedSpace.SharpWaste.Gap.GridBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cost of trimming full windows along the two walls and the cut -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {p q S η y B τ a : ℝ}
variable {side : Bool} {l u t short E v e b allowance : ℝ} {g stride d : ℕ}
    {ok : ℝ → Prop}
    (Msh : BandMesh f R false side p q y l u B (η * x ^ 24) (τ * x ^ 12) t
      short S η E g stride (stride * d) v e (a / x ^ 12) b allowance ok)

open CoverGrid

namespace BandMesh


open scoped Interval

theorem trimmed_width (hy : y ∈ Icc 0 L) (pad w : ℝ) (i j : ℕ) :
    let G := (f false).flow
    let strip := fun t => edge G (velocity a x) pad (Msh.labelsAt i) (Msh.labelsAt j) t
    volume (Msh.anchors i w \ Msh.trimmed pad w i j) ≤
      ENNReal.ofReal (strip 0) + ENNReal.ofReal (strip L) +
      (ENNReal.ofReal (strip y) + ENNReal.ofReal (strip y)) := by
  intro G strip
  let A := Icc 0 (strip 0)
  let B := Icc (L - strip L - w) (L - w)
  let C := Icc (y - strip y - w) (y - w)
  let D := Icc y (y + strip y)
  have sub : Msh.anchors i w \ Msh.trimmed pad w i j ⊆ (A ∪ B) ∪ (C ∪ D) := by
    rintro z ⟨mem,out⟩
    by_cases lo : z ≤ strip 0
    · exact .inl (.inl ⟨mem.1.1.1.1,lo⟩)
    by_cases hi : L - strip L - w ≤ z
    · exact .inl (.inr ⟨hi,le_sub_iff_add_le.mpr mem.1.2.2.2.2⟩)
    have mid : y - strip y - w ≤ z ∧ z ≤ y + strip y := by
      have ex : ¬ (z < y - strip y - w ∨ y + strip y < z) :=
        fun h => out ⟨⟨mem,lt_of_not_ge lo,lt_of_not_ge hi⟩,h⟩
      exact ⟨le_of_not_gt (fun h => ex (.inl h)),le_of_not_gt (fun h => ex (.inr h))⟩
    right
    have pos := mem.1.2.1
    have stop := mem.1.2.2.1
    cases side
    · rw [spanInterval,uIcc_of_ge (remote_order hy).1] at stop
      exact .inl ⟨mid.1,le_sub_iff_add_le.mpr stop.2⟩
    rw [spanInterval,uIcc_of_le (remote_order hy).2] at pos
    exact .inr ⟨pos.1,mid.2⟩
  apply (measure_mono sub).trans
  apply (measure_union_le _ _).trans
  apply (add_le_add (measure_union_le A B) (measure_union_le C D)).trans
  unfold A B C D
  simp only [Real.volume_Icc,sub_zero,add_sub_cancel_left]
  rw [show L - w - (L - strip L - w) = strip L by ring,
    show y - w - (y - strip y - w) = strip y by ring]

theorem trim_cost {j : ℕ → ℕ} {N : ℕ} {pad w price : ℝ}
    (hy : y ∈ Icc 0 L) (na : 0 ≤ velocity a x) (nh : 0 ≤ pad)
    (edges : ∀ q ∈ Icc 0 L, (∑ i ∈ Finset.range N, edge (f false).flow (velocity a x) pad
      (Msh.labelsAt (j i)) (Msh.labelsAt (j (i + 1))) q) ≤ price) :
    (∑ i ∈ Finset.range N, volume (Msh.anchors (j i) w \
      Msh.trimmed pad w (j i) (j (i + 1)))) ≤ 4 * ENNReal.ofReal price := by
  let strip := fun q i => edge (f false).flow (velocity a x) pad
    (Msh.labelsAt (j i)) (Msh.labelsAt (j (i + 1))) q
  have bound (q) (hq : q ∈ Icc 0 L) :
      (∑ i ∈ Finset.range N, ENNReal.ofReal (strip q i)) ≤ ENNReal.ofReal price := by
    have nn (i) : 0 ≤ strip q i := by unfold strip CoverGrid.edge height; positivity
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => nn i)]
    exact ENNReal.ofReal_le_ofReal (edges q hq)
  apply (Finset.sum_le_sum (s := Finset.range N)
    (fun i _ => Msh.trimmed_width hy pad w (j i) (j (i + 1)))).trans
  simp only [Finset.sum_add_distrib]
  apply (add_le_add (add_le_add (bound _ (left_mem_Icc.mpr (hy.1.trans hy.2)))
    (bound _ (right_mem_Icc.mpr (hy.1.trans hy.2)))) (add_le_add (bound _ hy) (bound _ hy))).trans
  exact le_of_eq (by ring)

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
