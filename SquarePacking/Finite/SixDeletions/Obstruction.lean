module

public import SquarePacking.Finite.SixDeletions.Budget

/-! # A lower bound on the cost of extending prescribed corner measures

The tests at sides 6 through 9 concern only measures dominating the specified
corner pieces. Disjoint closed probes may approach a touching configuration,
so we use the limit of the charges from positive gaps.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace SquarePacking.Finite.SixDeletions

structure ProbeRow where
  side : ℕ
  depthTenths : ℕ
  prescribed : ℕ
  arm : List ℕ
  middle : ℕ
  lower : ℕ

def probes : List ProbeRow :=
  [⟨6, 28, 25631372120, [547944407, 415099223], 668471298, 30152017938⟩,
   ⟨7, 30, 36014772432, [532600051, 698128166, 738804187], 0, 43892902048⟩,
   ⟨8, 39, 53012811736, [488282438, 337461789, 302335700], 494330320, 58019461764⟩,
   ⟨9, 40, 64029993664, [534536637, 706881085, 741868947, 776927402], 0, 75070849948⟩]

def ProbeRow.deficit (r : ProbeRow) : ℕ := 4 * r.arm.sum + r.middle

private theorem checked {r : ProbeRow} (hr : r ∈ probes) :
    r.lower = r.prescribed + r.deficit ∧ (r.side ^ 2 - 6) * scale < r.lower := by
  simp only [probes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> decide

/-- The input from the four rotated arms, plus a central probe for even sides.
Both measures use ordinary units. The tabulated costs use billionths. -/
def ProbeRow.Test (r : ProbeRow) (ν : Measure Point) : Prop :=
  ν.real (rect r.side r.side) = (r.prescribed : ℝ) / scale ∧
    ∃ Q : ℝ → Fin (4 * r.arm.length + if Even r.side then 1 else 0) → UnitSquare,
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ i, (Q ε i).closedTile ⊆ rect r.side r.side) ∧
        Pairwise fun i j => Disjoint (Q ε i).closedTile (Q ε j).closedTile) ∧
      Tendsto (fun ε => ∑ i, (1 - ν.real (Q ε i).closedTile)) (𝓝[>] 0)
        (𝓝 ((r.deficit : ℝ) / scale))

private theorem probe_sum_le {μ ν : Measure Point} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {B : Set Point} (h : ν ≤ μ) (cover : ∀ q : UnitSquare, q.closedTile ⊆ B →
      1 ≤ μ.real q.closedTile) {n : ℕ} (Q : Fin n → UnitSquare)
    (hc : ∀ i, (Q i).closedTile ⊆ B)
    (hd : Pairwise fun i j => Disjoint (Q i).closedTile (Q j).closedTile) :
    ∑ i, (1 - ν.real (Q i).closedTile) ≤ μ.real B - ν.real B := by
  let U := ⋃ i, (Q i).closedTile
  have hm (i) := (Q i).isClosed_closedTile.measurableSet
  have hU : MeasurableSet U := MeasurableSet.iUnion hm
  have out : ν.real (B \ U) ≤ μ.real (B \ U) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (h _)
  rw [measureReal_sdiff (iUnion_subset hc) hU, measureReal_sdiff (iUnion_subset hc) hU] at out
  calc
    _ ≤ ∑ i, (μ.real (Q i).closedTile - ν.real (Q i).closedTile) :=
      Finset.sum_le_sum fun i _ => sub_le_sub (cover _ (hc i)) le_rfl
    _ = μ.real U - ν.real U := by
      rw [Finset.sum_sub_distrib, ← measureReal_iUnion_fintype hd hm,
        ← measureReal_iUnion_fintype hd hm]
    _ ≤ _ := by linarith

/-- A nonnegative extension has at least the tabulated cost. This rules out
the strict budget required by the covering argument for these four inputs. -/
theorem extension_cost {r : ProbeRow} (hr : r ∈ probes) {ν μ : Measure Point}
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] (test : r.Test ν) (h : ν ≤ μ)
    (cover : ∀ q : UnitSquare, q.closedTile ⊆ rect r.side r.side → 1 ≤ μ.real q.closedTile) :
    ((r.side ^ 2 - 6 : ℕ) : ℝ) < (r.lower : ℝ) / scale ∧
      (r.lower : ℝ) / scale ≤ μ.real (rect r.side r.side) := by
  obtain ⟨he, ht⟩ := checked hr
  obtain ⟨cost, Q, poses, lim⟩ := test
  have low : (r.deficit : ℝ) / scale ≤
      μ.real (rect r.side r.side) - ν.real (rect r.side r.side) :=
    le_of_tendsto lim (poses.mono fun ε he => probe_sum_le h cover (Q ε) he.1 he.2)
  constructor
  · apply (lt_div_iff₀ (by norm_num [scale] : (0 : ℝ) < scale)).mpr
    exact_mod_cast ht
  · rw [he, Nat.cast_add, add_div, ← cost]
    linarith

end SquarePacking.Finite.SixDeletions
