module

public import SquarePacking.Deficiency.WallSequence.Scales
public import SquarePacking.Deficiency.WallAllocation.Cut
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A middle cut and W17 exclusions before the sampling step -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open WastedSpace.SharpWaste
open Filter Spans Charging PhysicalWindows WallAllocation
open WallEndpoints (left right)

variable {n k : ℕ} {δ : ℝ} {I : Finset ℤ} {P : Packing (Fin n) k k}

def Exclusion (dir : TransportDirection) (Q : ↥I → Tube P.pinwheelCompletion δ)
    (R : ↥I → Work) (W width threshold : ℝ) :=
  ∃ X : Set ℝ, MeasurableSet X ∧ volume X ≤ ENNReal.ofReal width ∧
    ∀ x ∈ Icc (0 : ℝ) k, x ∉ X → ∃ i : ↥I, x ∈ labels W i ∧
      pathLoss (magnitude P.pinwheelCompletion δ dir) (Q i) (R i) (fun _ => x) ≤
        ENNReal.ofReal threshold

structure Cut (height : ℕ) (dir : TransportDirection) (Q : ↥I → Tube P.pinwheelCompletion δ)
    (R : ↥I → Work) (E ε t : ℝ) : Prop where
  interior : t ∈ Icc (0 : ℝ) k
  near : t ∈ Icc ((height : ℝ) / 2 - E ^ 2) ((height : ℝ) / 2 + E ^ 2)
  charge : sectionCost Q R (E ^ (1 / 8 : ℝ)) (E ^ (-5 / 6 : ℝ)) (E ^ (-1 / 2 : ℝ)) t ≤
    ENNReal.ofReal (ε * E)
  heights : Exclusion dir Q R (E ^ (1 / 8 : ℝ)) (ε * height) ε
  columns : let e := E ^ (-1 / 3 : ℝ)
            Exclusion dir Q R (E ^ (1 / 8 : ℝ)) (ε * (E / e ^ 2)) (ε * (e ^ 2 * (E / e)))

/-- Both exclusions work for the same grid, without having to pick a
tolerance for each subsequent mesh. The near-midpoint cut pays o(E). -/
theorem cuts {c α ε : ℝ} (pc : 0 < c) (pa : 0 < α) (pe : 0 < ε) (K D : ℝ) :
    ∀ᶠ height : ℕ in atTop, ∀ {k : ℕ}, height ≤ k →
      let E := c * (height : ℝ) ^ (3 / 8 : ℝ)
      let e := E ^ (-1 / 3 : ℝ)
      let l := left e
      let r := right k e
      let δ := E ^ (-1 / 12 : ℝ)
      ∀ {n : ℕ} {P : Packing (Fin n) k k} {dir : TransportDirection}
        {I : Finset ℤ} {Q : ↥I → Tube P.pinwheelCompletion δ} {R : ↥I → Work}
        {F : TransverseFlow (dir.sectionVelocity (capVelocity P.pinwheelCompletion δ)) l}
        {J A ρ ξ b γ η : ℝ},
        P.waste ≤ E →
        Grid F r (E ^ (1 / 8 : ℝ)) (E ^ (1 / 9 : ℝ)) 10 e α (E ^ (-1 / 8 : ℝ))
          K J A ρ ξ D b γ I Q →
        γ ≤ 1 / 10 → profiles Q R l r K ρ η → ∃ t, Cut height dir Q R E ε t := by
  obtain ⟨C, B, _, _, pick⟩ := choose_cut
  obtain ⟨T, V, pt, pv, good⟩ := good_columns (le_refl 10) pa (half_pos pe)
  have grow := growth pc
  filter_upwards [grow.eventually (pick K D), grow.eventually (good K D), room pc 2,
    grow.eventually (section_small pe C B), widths pc pe pt pv,
    grow.eventually (eventually_gt_atTop 0)] with height cut cols space size width pos
  intro k le E e l r δ n P dir I Q R F J A ρ ξ b γ η waste grid narrow data
  change 0 < E at pos
  have pl : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have ep : 0 < e := Real.rpow_pos_of_pos pos _
  have board : Icc ((height : ℝ) / 2 - E ^ 2) ((height : ℝ) / 2 + E ^ 2) ⊆ Icc (0 : ℝ) k := by
    change 2 * E ^ 2 ≤ (height : ℝ) at space
    have order : (height : ℝ) ≤ k := Nat.cast_le.mpr le
    exact Icc_subset_Icc (by linarith) (by linarith)
  have span (i : ↥I) : Icc ((height : ℝ) / 2 - E ^ 2) ((height : ℝ) / 2 + E ^ 2) ⊆
      Icc (R i).first (R i).last := by
    obtain ⟨a, z, _⟩ := data i
    have hx := (WallEndpoints.horizon pl e).2.2.2.2
    have early : l ≤ -10 := (hx (left_mem_Icc.mpr (by linarith))).1
    have late : (k : ℝ) + 10 ≤ r := (hx (right_mem_Icc.mpr (by linarith))).2
    exact board.trans (Icc_subset_Icc (by linarith [a.2]) (by linarith [z.1]))
  obtain ⟨t, ht, bound⟩ := cut pl waste grid narrow data (E ^ (-5 / 6 : ℝ))
    (by positivity) (E ^ (-1 / 2 : ℝ)) ((height : ℝ) / 2) span
  have avail := cols pl waste grid narrow data
  obtain ⟨wide, thin⟩ := width P.waste ⟨P.waste_nonneg pl pl, waste⟩
  refine ⟨t, board ht, ht, bound.trans (ENNReal.ofReal_le_ofReal size), ?_, ?_⟩
  · obtain ⟨X, mx, w, g⟩ := avail ε pe
    exact ⟨X, mx, w.trans wide, g⟩
  · obtain ⟨X, mx, w, g⟩ := avail (ε * (e ^ 2 * (E / e))) (by positivity)
    exact ⟨X, mx, w.trans thin, g⟩

end SquarePacking.Deficiency.WallSequence
