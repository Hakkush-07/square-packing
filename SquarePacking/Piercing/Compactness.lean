module

public import SquarePacking.HypercubePacking.Basic
import SquarePacking.HypercubePacking.PackingLimits
import Mathlib.Tactic.Positivity

/-! # Compactness for piercing the interiors of unit cubes

The centre and the inverse frame of each tile belong to a bounded set.
Passing to a limit preserves containment, and each hit in the interior of
the limiting tile persists along the convergent subsequence.
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace SquarePacking.Piercing

open HypercubePacking

variable {d : ℕ} {L : ℝ}

private theorem center_inside (q : UnitCube d) : q.center ∈ q.openTile := by
  apply UnitCube.mem_openTile.mpr
  intro i
  simp [UnitCube.coord]

/-- Containment passes to the limit, first on the open tile and then by closure. -/
private theorem limit_contained {q : ℕ → UnitCube d} {Q : UnitCube d} {x : ℕ → ℝ}
    (hq : Tendsto (fun n => (q n).parameters) atTop (𝓝 Q.parameters))
    (hx : Tendsto x atTop (𝓝 L)) (hc : ∀ n, (q n).closedTile ⊆ container d (x n)) :
    Q.closedTile ⊆ container d L := by
  rw [← Q.closure_openTile]
  refine closure_minimal ?_ isClosed_Icc
  intro p hp
  have he : ∀ᶠ n in atTop, p ∈ container d (x n) :=
    (UnitCube.eventually_inside_openTile hq hp).mono
      (fun n hn => hc n ((q n).openTile_subset_closedTile hn))
  obtain ⟨n, hn⟩ := he.exists
  exact ⟨hn.1, fun i => ge_of_tendsto hx (he.mono fun _ h => h.2 i)⟩

/-- A sequence of mark sets that eventually retains an interior hit for each
tile already covers a slightly larger container at some finite stage. -/
private theorem cover_stage (S : ℕ → Finset (HypercubePacking.Point d))
    (h : ∀ q : UnitCube d, q.closedTile ⊆ container d L →
      ∃ p ∈ q.openTile, ∀ᶠ n in atTop, p ∈ S n) :
    ∃ n : ℕ, ∀ q : UnitCube d, q.closedTile ⊆ container d (L + 1 / (n + 1 : ℝ)) →
      ∃ p ∈ S n, p ∈ q.openTile := by
  by_contra! hm
  choose q hc miss using hm
  have bounded (n) : (q n).center ∈ Metric.closedBall 0 (max 0 (L + 1)) := by
    have hq := hc n ((q n).openTile_subset_closedTile (center_inside (q n)))
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_left ..)]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (q n).center i from hq.1 i)]
    apply (hq.2 i).trans
    refine le_trans (add_le_add le_rfl ?_) (le_max_right ..)
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr (by simp)
  obtain ⟨Q, φ, hφ, ht⟩ := exists_subseq_cube_parameters (fun n (_ : Unit) => q n)
    (max 0 (L + 1)) (fun n _ => bounded n)
  have hx : Tendsto (fun n => L + 1 / (φ n + 1 : ℝ)) atTop (𝓝 L) := by
    simpa using (tendsto_const_nhds (x := L)).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
  have hQ := limit_contained (q := fun n => q (φ n)) (ht ()) hx (fun n => hc (φ n))
  obtain ⟨p, hp, hS⟩ := h (Q ()) hQ
  have he := UnitCube.eventually_inside_openTile (q := fun n => q (φ n)) (ht ()) hp
  obtain ⟨n, hn, hs⟩ := (he.and (hφ.tendsto_atTop.eventually hS)).exists
  exact miss (φ n) p hs hn

/-- The same interior piercing set works for some strictly larger side. -/
theorem interior_cover_thickens (S : Finset (HypercubePacking.Point d))
    (h : ∀ q : UnitCube d, q.closedTile ⊆ container d L → ∃ p ∈ S, p ∈ q.openTile) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : UnitCube d, q.closedTile ⊆ container d (L + ε) →
      ∃ p ∈ S, p ∈ q.openTile := by
  obtain ⟨n, hn⟩ := cover_stage (L := L) (fun _ => S) (by
    intro q hq
    obtain ⟨p, hs, hp⟩ := h q hq
    exact ⟨p, hp, Eventually.of_forall fun _ => hs⟩)
  exact ⟨1 / (n + 1 : ℝ), by positivity, hn⟩

/-- A finite initial segment of a dense sequence pierces every open tile. -/
theorem exists_interior_cover (d : ℕ) (L : ℝ) :
    ∃ S : Finset (HypercubePacking.Point d), ∀ q : UnitCube d, q.closedTile ⊆ container d L →
      ∃ p ∈ S, p ∈ q.openTile := by
  classical
  let f := TopologicalSpace.denseSeq (HypercubePacking.Point d)
  let S (n : ℕ) := (Finset.range n).image f
  obtain ⟨n, hn⟩ := cover_stage (L := L) S (by
    intro q _
    have dense : DenseRange f := TopologicalSpace.denseRange_denseSeq _
    obtain ⟨k, hk⟩ := dense.exists_mem_open q.isOpen_openTile ⟨_, center_inside q⟩
    refine ⟨f k, hk, ?_⟩
    filter_upwards [eventually_gt_atTop k] with m hm
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hm, rfl⟩)
  exact ⟨S n, fun q hq => hn q (hq.trans (Icc_subset_Icc le_rfl
    (fun _ => le_add_of_nonneg_right (by positivity))))⟩

end SquarePacking.Piercing
