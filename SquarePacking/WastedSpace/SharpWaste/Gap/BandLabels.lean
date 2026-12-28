module

public import SquarePacking.WastedSpace.SharpWaste.Gap.LowFields
public import SquarePacking.WastedSpace.SharpWaste.Spans.UniformTravel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Projecting a whole band to the entering labels -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Spans Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {p q σ S η a b : ℝ} {j : Bool} {Y : Set Point}

theorem near_test {z : Point} (mem : z ∈ testMargin x j Y) :
    ∃ y ∈ Y, dist z ((axis j).physical y) ≤ 3 * x ^ 2 + 7 := by
  obtain ⟨u,hu,du⟩ := Metric.mem_thickening_iff.mp
    (Metric.cthickening_subset_thickening' (by positivity : 0 < 3 * x ^ 2 + 4)
      (show 3 * x ^ 2 + 3 < 3 * x ^ 2 + 4 by linarith) _ mem)
  obtain ⟨_,⟨y,hy,rfl⟩,dv⟩ := Metric.mem_thickening_iff.mp
    (Metric.cthickening_subset_thickening' (by norm_num : (0 : ℝ) < 3)
      (by norm_num : (2 : ℝ) < 3) _ hu)
  exact ⟨y,hy,(dist_triangle _ u _).trans (by linarith)⟩

/-- If a whole section is covered then every label in the cell visits
the region. The launch width does not have to be paid again. -/
theorem marked_visit {U : Set Point} {i : ↥(f j).grid} (hit : i ∈ marked f R j U)
    {y : ℝ} (hy : y ∈ labels (x ^ 2) i) :
    ∃ t, (axis j).physical ((f j).flow.position t y,t) ∈ U := by
  obtain ⟨t,_,sec⟩ := marked_iff.mp hit
  have info := (f j).retained.tube i
  refine ⟨t,?_⟩
  rw [info.axis] at sec
  apply sec
  rw [strip,info.left,info.right,info.pos]
  exact ⟨(f j).flow.strictMono_position t hy.1,(f j).flow.strictMono_position t hy.2⟩

def bandCost (x p σ b V : ℝ) :=
  let a := 2 * (p * x ^ 6) ^ 2
  ENNReal.ofReal (2 / x ^ 12) *
    (ENNReal.ofReal a * ENNReal.ofReal (2 * (b + 3 * x ^ 2 + 7 + V)) +
      ENNReal.ofReal (σ / 5 * a * x ^ 30))

theorem RunBudget.band_labels (budget : RunBudget f R p q S σ η)
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (ns : 0 ≤ σ)
    {V : ℝ} (travel : ∀ t y, |(f j).flow.position t y - y| ≤ V)
    (band : ∀ y ∈ Y, |y.1 - a| ≤ b) :
    (∑ i ∈ marked f R j (testMargin x j Y), lowBill f R j i) ≤ bandCost x p σ b V := by
  let c := b + 3 * x ^ 2 + 7 + V
  have cover (i) (hit : i ∈ marked f R j (testMargin x j Y)) :
      labels (x ^ 2) i ⊆ Icc (a - c) (a + c) := by
    intro y hy
    obtain ⟨t,ht⟩ := marked_visit hit hy
    obtain ⟨u,hu,near⟩ := near_test ht
    rw [(axis j).physical.isometry.dist_eq,Prod.dist_eq,max_le_iff] at near
    have le := near.1
    rw [Real.dist_eq] at le
    unfold c
    constructor <;> linarith [abs_le.mp le,abs_le.mp (travel t y),abs_le.mp (band u hu)]
  have px := zero_lt_one.trans_le budget.2.2.2.2.2.2.2.2.1
  have est := budget.low_labels hl hp hs px ns _ cover
  rw [Real.volume_Icc,show a + c - (a - c) = 2 * c by ring] at est
  exact est

end SquarePacking.WastedSpace.SharpWaste.Gap
