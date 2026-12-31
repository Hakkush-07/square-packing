module

public import SquarePacking.SquareCovering.Sharp.LocalMass

/-! # The total local excess along all tile boundaries -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering.Sharp

variable {n : ℕ} {t : Fin n → UnitSquare} {L r : ℝ}

private theorem centers (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hr : 0 ≤ r) (s : Finset (Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ)))) (U : Set Point) :
    ∑ i ∈ s, localWaste U (r + 1) (complete t L i).center ≤ localCount r * volume U := by
  classical
  have eq (p : Point) : localWaste U (r + 1) p =
      ∫⁻ x in U, (disk p (r + 1)).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    rw [lintegral_indicator (measurableSet_disk ..)]
    simp [localWaste, Measure.restrict_apply, measurableSet_disk]
  simp_rw [eq]
  rw [← lintegral_finsetSum _ (fun i _ =>
    measurable_const.indicator (measurableSet_disk (complete t L i).center (r + 1)))]
  calc
    _ ≤ ∫⁻ _ in U, localCount r := by
      refine lintegral_mono fun x => ?_
      obtain ⟨a, size, mem, _⟩ := completed_count c hl opt x hr
      simp only [Set.indicator, Finset.sum_boole]
      apply le_trans _ size
      exact Nat.cast_le.mpr (Finset.card_le_card fun i hi =>
        (mem i).mpr (mem_disk_comm.mp (Finset.mem_filter.mp hi).2))
    _ = _ := by simp

/-- Only the discarded pieces in the neighborhood of the region being charged
are needed. Keep them separate even if two remainders coincide. -/
def ContainsMass (t : Fin n → UnitSquare) (L : ℝ) (U : Fin n → Set Point) (p : Point) :=
  ∀ i, disk p 12 ∩ remainder t L i ⊆ U i

theorem ContainsMass.bound {U : Fin n → Set Point} {p : Point} (h : ContainsMass t L U p) :
    localMass t L 12 p ≤ ∑ j, localWaste (U j) 12 p :=
  Finset.sum_le_sum fun j _ => measure_mono fun _ hx => ⟨hx.1, h j hx⟩

theorem sum_buffer_sup (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hr : 0 ≤ r) (U : Fin n → Set Point) :
    ∑' i, (⨆ p ∈ (complete t L i).closedTile, ∑ j, localWaste (U j) r p) ≤
      localCount r * ∑ j, volume (U j) := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  calc
    _ ≤ ∑ i ∈ s, ∑ j, localWaste (U j) (r + 1) (complete t L i).center := by
      refine Finset.sum_le_sum fun i _ => iSup_le fun p => iSup_le fun hp => ?_
      exact Finset.sum_le_sum fun j _ => (complete t L i).localWaste_le_center hp _ _
    _ ≤ _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => centers c hl opt hr s (U j)

/-- Control the sum of tile suprema, so that restricting to any subarc
of an edge does not require a trace estimate on the density. -/
theorem sum_mass_sup (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hr : 0 ≤ r) :
    ∑' i, (⨆ p ∈ (complete t L i).closedTile, localMass t L r p) ≤
      localCount r * ENNReal.ofReal (n - L ^ 2) := by
  rw [← total_remainders c hl]
  exact sum_buffer_sup c hl opt hr (remainder t L)

/-- Count all four edges of each completed tile, even on shared boundaries. -/
theorem edge_mass (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hr : 0 ≤ r) :
    ∑' i, (complete t L i).boundaryLIntegral (localMass t L r) ≤
      4 * (localCount r * ENNReal.ofReal (n - L ^ 2)) := by
  calc
    _ ≤ ∑' i, 4 * ⨆ p ∈ (complete t L i).closedTile, localMass t L r p :=
      tsum_le_tsum fun i => (complete t L i).boundaryLIntegral_le _
    _ = _ := ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul_right (sum_mass_sup c hl opt hr) _

end SquarePacking.SquareCovering.Sharp
