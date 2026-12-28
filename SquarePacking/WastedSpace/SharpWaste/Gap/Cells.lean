module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Fields
public import SquarePacking.WastedSpace.SharpWaste.Spans.PathExceptions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Good entering cells at an arbitrary section
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool} {z : Point} {p b μ : ℝ}

private theorem label_strip {y u t : ℝ} {i : ↥(f j).grid}
    (h : (f j).flow.label (u, y) ∈ labels (x ^ 2) i) :
    move (f j).flow y t u ∈ strip ((f j).large i) t := by
  have a := (f j).retained.tube i
  rw [strip,a.left,a.right,a.pos]
  exact ⟨(f j).flow.strictMono_position t h.1,(f j).flow.strictMono_position t h.2⟩

/-- At any sample section remove entire high-floor cells in addition
to the labels already omitted by the retained grid. The same cell then
works for all times on a surviving path. -/
theorem good_cells (hl : 0 ≤ L) (start : s ≤ -4) (stop : L + 5 ≤ r)
    (pw : 0 < x ^ 2) (sg : γ ≤ 1 / 10) (small : 1 / x ^ 3 ≤ x ^ 2 / 4)
    (nf : 0 ≤ ξ) (pb : 0 < b) (adj : ∀ i, Adjusted (windows f i) (R i))
    (j : Bool) {y : ℝ} (hy : y ∈ Icc 0 L) :
    ∃ V : Set ℝ, MeasurableSet V ∧
      volume V ≤ ENNReal.ofReal (Z * x ^ 23) +
        ENNReal.ofReal (24 * ξ * ((diskArea 200).toReal * P.waste) / b) ∧
      ∀ u ∈ Icc 0 L, u ∉ V →
        ∃ i, ((f j).large i).floor / ((f j).large i).M ≤ b / 4 ∧
          ∀ t ∈ Icc 0 L, live f R j (move (f j).flow y t u,t) i := by
  classical
  have hy' : y ∈ Icc s r := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  obtain ⟨X,mx,sx,ok⟩ := path_cover (f j) hy'
  let S := Finset.univ.filter (fun i : ↥(f j).grid =>
    b / 4 ≤ ((f j).large i).floor / ((f j).large i).M)
  let I := fun i => strip ((f j).large i) y
  have bound := floor_width (f j).retained hl pw sg small nf pb S
    (fun _ hi => (Finset.mem_filter.mp hi).2)
  refine ⟨X ∪ ⋃ i ∈ S, I i,mx.union (S.measurableSet_biUnion fun _ _ => measurableSet_Ioo),
    (measure_union_le ..).trans (add_le_add sx ?_),?_⟩
  · apply (measure_biUnion_finset_le S I).trans
    apply le_trans (b := ∑ _i ∈ S, ENNReal.ofReal (3 * x ^ 2))
    · apply Finset.sum_le_sum
      intro i _
      have a := (f j).retained.tube i
      have time : y ∈ Icc ((f j).large i).l ((f j).large i).r := by
        rwa [a.start,a.stop]
      have w := ((long_size (f j).retained pw sg small i).2 y time).1
      dsimp only [I,strip]
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_le_ofReal w
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity),
      Finset.sum_const,nsmul_eq_mul]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ pb]
    linarith only [bound]
  intro u hu out
  obtain ⟨i,hi⟩ := ok u hu fun z => out (.inl z)
  have outside : i ∉ S := by
    intro mem
    have hit := label_strip (f := f) (j := j) (i := i) (y := y) (u := u) (t := y) hi
    rw [move,show (f j).flow.position y ((f j).flow.label (u,y)) = u from
      (f j).flow.position_label (u,y)] at hit
    exact out (.inr (mem_iUnion₂.mpr ⟨i,mem,hit⟩))
  refine ⟨i,le_of_not_gt (fun h => outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.le⟩)),?_⟩
  intro t ht
  have a := (f j).retained.tube i
  obtain ⟨lo,up⟩ := adj ⟨j,.inl i⟩
  change _ ∈ Icc (((f j).large i).l + 2 - 1/4) (((f j).large i).l + 2) at lo
  change _ ∈ Icc (((f j).large i).r - 3) (((f j).large i).r - 3 + 1/4) at up
  rw [a.start] at lo
  rw [a.stop] at up
  exact ⟨⟨by linarith [lo.2,ht.1],by linarith [up.1,ht.2]⟩,label_strip hi⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
