module

public import SquarePacking.CubePacking.Sections.Basic

/-! # Scores of individual cubes and the two caps cut off by the central slab -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.CubePacking.UnitCube

def lowerCap (q : UnitCube) (t : ℝ) : Set Point3 := q.closedTile ∩ {p | p 2 < t}
def upperCap (q : UnitCube) (t : ℝ) : Set Point3 := q.closedTile ∩ {p | t < p 2}

/-- Central symmetry gives half the unit volume above the middle plane. -/
theorem upperCap_center_eq_half (q : UnitCube) : volume.real (q.upperCap (q.center 2)) = 1 / 2 := by
  let H := q.upperCap (q.center 2)
  let f (p : Point3) := (q.center + q.center) - p
  have hsym (p : Point3) : q.coord (f p) = -q.coord p := by
    have he : f p - q.center = -(p - q.center) := by dsimp [f]; abel
    simp [coord, he]
  have ht (p : Point3) : f p ∈ q.closedTile ↔ p ∈ q.closedTile := by
    simp only [mem_closedTile, hsym, Pi.neg_apply, abs_neg]
  have heq : H ∪ f ⁻¹' H = q.closedTile \ {p | p 2 = q.center 2} := by
    ext p
    change ((_ ∧ q.center 2 < p 2) ∨ (f p ∈ q.closedTile ∧ q.center 2 < f p 2)) ↔
      (p ∈ q.closedTile ∧ p 2 ≠ q.center 2)
    rw [ht]
    change ((_ ∧ _) ∨ (_ ∧ q.center 2 < q.center 2 + q.center 2 - p 2)) ↔ _
    constructor
    · rintro (⟨hp,hz⟩ | ⟨hp,hz⟩) <;> exact ⟨hp, by linarith⟩
    · rintro ⟨hp,hz⟩
      rcases lt_or_gt_of_ne hz with h | h
      · exact Or.inr ⟨hp, by linarith⟩
      · exact Or.inl ⟨hp, h⟩
  have hzero : volume {p : Point3 | p 2 = q.center 2} = 0 :=
    Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) 2 (q.center 2)
  have hvol : volume.real (H ∪ f ⁻¹' H) = 1 := by
    rw [measureReal_def, heq, measure_sdiff_null hzero, q.volume_closedTile, ENNReal.toReal_one]
  have hd : Disjoint H (f ⁻¹' H) := by
    apply disjoint_left.mpr
    intro p hp hr
    have h₁ : q.center 2 < p 2 := hp.2
    have h₂ : q.center 2 < q.center 2 + q.center 2 - p 2 := hr.2
    linarith
  have hm : MeasurableSet H := q.isClosed_closedTile.measurableSet.inter
    (measurableSet_lt measurable_const (measurable_pi_apply 2))
  have hf := volume.measurePreserving_sub_left (q.center + q.center)
  have hv : volume (f ⁻¹' H) = volume H := hf.measure_preimage hm.nullMeasurableSet
  have hfin : volume H ≠ ⊤ := ((measure_mono (inter_subset_left (s := q.closedTile))).trans_lt
    (by simp)).ne
  rw [measureReal_union' hd hm hfin (hv.trans_ne hfin), show volume.real (f ⁻¹' H) = volume.real H
    from congrArg ENNReal.toReal hv] at hvol
  change volume.real H = 1 / 2
  linarith

/-- Section 4's score for a cube near a single wall, independent of the container side. -/
def boundaryScore (q : UnitCube) : ℝ :=
  volume.real (q.closedTile ∩ {p | 1 ≤ p 2}) + volume.real (q.sectionAt 1) / 2

theorem one_le_centralScore_of_caps (q : UnitCube) {k : ℕ}
    (hl : volume.real (q.lowerCap 1) ≤ volume.real (q.sectionAt 1) / 2)
    (hu : volume.real (q.upperCap (k - 1 : ℝ)) ≤ volume.real (q.sectionAt (k - 1 : ℝ)) / 2) :
    1 ≤ q.centralScore k := by
  let S := q.closedTile ∩ centralSlab k
  let L := q.lowerCap 1
  let U := q.upperCap (k - 1 : ℝ)
  have hcov : q.closedTile ⊆ (L ∪ S) ∪ U := by
    intro p hp
    by_cases h₁ : p 2 < 1
    · exact Or.inl (Or.inl ⟨hp, h₁⟩)
    by_cases h₂ : (k : ℝ) - 1 < p 2
    · exact Or.inr ⟨hp, h₂⟩
    · exact Or.inl (Or.inr ⟨hp, le_of_not_gt h₁, le_of_not_gt h₂⟩)
  have hsub : (L ∪ S) ∪ U ⊆ q.closedTile :=
    union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left
  have hfin : volume ((L ∪ S) ∪ U) < ∞ :=
    (measure_mono hsub).trans_lt (by simp)
  have hm := measureReal_mono (μ := volume) hcov hfin.ne
  rw [show volume.real q.closedTile = 1 by simp [measureReal_def]] at hm
  have hs := measureReal_union_le (μ := volume) L S
  have ht := measureReal_union_le (μ := volume) (L ∪ S) U
  change 1 ≤ volume.real S + _
  change volume.real L ≤ _ at hl
  change volume.real U ≤ _ at hu
  linarith

/-- Each coordinate displacement from the cube's center is at most `√3/2 < 1`. -/
theorem abs_coord_sub_lt_one (q : UnitCube) {p : Point3} (hp : p ∈ q.closedTile) (j : Fin 3) :
    |p j - q.center j| < 1 := by
  let v : Euclidean3 := WithLp.toLp 2 (p - q.center)
  have hu (j : Fin 3) : |(q.orientation.symm v).ofLp j| ≤ 1 / 2 := q.mem_closedTile.mp hp j
  have hs : ‖v‖ ^ 2 ≤ 3 / 4 := by
    rw [← q.orientation.symm.norm_map v, EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin 3, (1 / 2 : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hu j) 2
      _ = _ := by norm_num
  have hlt : ‖v‖ < 1 := by nlinarith [sq_nonneg (‖v‖ - 1)]
  exact (PiLp.norm_apply_le v j).trans_lt hlt

theorem centralScore_eq_boundaryScore (q : UnitCube) {k : ℕ} (hk : 3 ≤ k)
    (hc : q.center 2 < 1) : q.centralScore k = q.boundaryScore := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have htop {p : Point3} (hp : p ∈ q.closedTile) : p 2 < (k : ℝ) - 1 := by
    linarith [(abs_lt.mp (q.abs_coord_sub_lt_one hp 2)).2]
  have hs : q.closedTile ∩ centralSlab k = q.closedTile ∩ {p | 1 ≤ p 2} := by
    ext p
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, (htop h.1).le⟩⟩
  have hu : q.sectionAt (k - 1 : ℝ) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact lt_irrefl ((k : ℝ) - 1) (htop hp)
  simp [centralScore, boundaryScore, hs, hu]

end SquarePacking.CubePacking.UnitCube
