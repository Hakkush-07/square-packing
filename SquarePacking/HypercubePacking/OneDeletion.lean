module

public import SquarePacking.HypercubePacking.BoundarySections
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # One deletion in arbitrary dimension

The two faces of the strip receive separate scores. A face beyond the center
receives at least half a unit. When the center lies in a boundary layer,
the near face still has nonnegative score, and the counting plane cuts a
section of volume at least one.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.HypercubePacking

namespace UnitCube

variable {m : ℕ} (q : UnitCube (m + 1))

private def sideScore (s : ℝ) : ℝ := (∫ u in 0..s, q.sectionArea u) + q.sectionArea s / 2

private theorem even_area (s : ℝ) : q.sectionArea (-s) = q.sectionArea s :=
  congrArg ENNReal.toReal (q.sectionDensity_neg s)

private theorem centralScore_eq_sides {k : ℕ} (hk : 2 ≤ k) :
    q.centralScore k = q.sideScore (q.center 0 - 1) + q.sideScore ((k : ℝ) - 1 - q.center 0) := by
  let a := 1 - q.center 0
  let b := (k : ℝ) - 1 - q.center 0
  have hab : a ≤ b := by dsimp [a,b]; linarith [show (2:ℝ) ≤ k by exact_mod_cast hk]
  have hslab := q.volumeReal_height_mem (S := Icc a b) measurableSet_Icc
  have he : {p : Point (m+1) | p 0 - q.center 0 ∈ Icc a b} = {p | p 0 ∈ Icc 1 ((k:ℝ)-1)} := by
    ext p; simp [a,b]
  rw [he, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_add_adjacent_intervals q.integrable_sectionArea.intervalIntegrable
      (q.integrable_sectionArea.intervalIntegrable (a := 0) (b := b))] at hslab
  have hL : ∫ u in a..0, q.sectionArea u = ∫ u in 0..(-a), q.sectionArea u := by
    simpa only [neg_neg] using UniformBand.left_half_integral q.even_area (-a)
  have hA (z : ℝ) : volume.real (q.sectionAt z) = q.sectionArea (z-q.center 0) := by
    simp [UnitCube.sectionArea, UnitCube.sectionDensity, measureReal_def]
  rw [centralScore, hslab, hL, hA, hA, show q.center 0-1 = -a by dsimp [a]; ring]
  unfold sideScore
  rw [q.even_area]
  dsimp [a,b]; ring

private theorem half_le_sideScore {s : ℝ} (hs : 0 ≤ s) : 1/2 ≤ q.sideScore s := by
  have h := (measurePreserving_add_left volume s).setIntegral_preimage_emb
    (Homeomorph.addLeft s).measurableEmbedding q.sectionArea (Ici s)
  have he : (fun u : ℝ => s+u) ⁻¹' Ici s = Ici 0 := by ext; simp
  rw [he] at h
  have hcap := q.cap_le_half_section hs
  rw [h, integral_Ici_eq_integral_Ioi] at hcap
  have hsum := intervalIntegral.integral_interval_add_Ioi
    (q.integrable_sectionArea.integrableOn (s := Ioi 0))
    (q.integrable_sectionArea.integrableOn (s := Ioi s))
  rw [← integral_Ici_eq_integral_Ioi (x := (0:ℝ))] at hsum
  change _ + _ = ∫ u in Ici 0, (q.sectionDensity u).toReal at hsum
  rw [q.integral_sectionDensity_half] at hsum
  unfold sideScore
  linarith

private theorem nonneg_sideScore_neg {s : ℝ} (hs : 0 ≤ s)
    (hw : s ≤ 1 - UniformBand.radius (q.heightRow 0)) : 0 ≤ q.sideScore (-s) := by
  rw [sideScore, q.even_area, intervalIntegral.integral_symm,
    UniformBand.left_half_integral q.even_area]
  linarith only [q.primitive_le_half_boundary hs hw]

end UnitCube

/-- The geometric estimates of the strip measure for arbitrary oriented unit hypercubes. -/
theorem stripEstimates {m k : ℕ} (hk : 3 ≤ k) : StripEstimates m k where
  central q _ hl hu := q.one_le_centralScore hl hu
  lower q hq hl := by
    obtain ⟨hlo,_⟩ := q.center_height_bounds hq
    have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
    constructor
    · rw [q.centralScore_eq_sides (by omega : 2 ≤ k), show q.center 0-1 = -(1-q.center 0) by ring]
      exact le_add_of_nonneg_of_le
        (q.nonneg_sideScore_neg (by linarith) (by linarith)) (q.half_le_sideScore (by linarith))
    · simpa [UnitCube.sectionArea, UnitCube.sectionDensity, measureReal_def] using
        q.one_le_boundary_section hlo hl.le
  upper q hq hu := by
    obtain ⟨_,hhi⟩ := q.center_height_bounds hq
    have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
    constructor
    · rw [q.centralScore_eq_sides (by omega : 2 ≤ k),
        show (k:ℝ)-1-q.center 0 = -(q.center 0-((k:ℝ)-1)) by ring]
      exact le_add_of_le_of_nonneg (q.half_le_sideScore (by linarith))
        (q.nonneg_sideScore_neg (by linarith) (by linarith))
    · have h := q.one_le_boundary_section (z := (k:ℝ)-q.center 0) (by linarith) (by linarith)
      rw [show 7/8-((k:ℝ)-q.center 0) = -(((k:ℝ)-7/8)-q.center 0) by ring, q.even_area] at h
      simpa [UnitCube.sectionArea, UnitCube.sectionDensity, measureReal_def] using h

/-- Removing one unit hypercube from the regular grid still requires side `k`
in every dimension `d ≥ 2`. -/
theorem minimumSide_pow_sub_one {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    minimumSide d (k ^ d - 1) = k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm 2 m]
  rcases eq_or_lt_of_le hk with rfl | h
  · exact minimumSide_two_pow_sub_one
  · exact minimumSide_pow_sub_one_of_strip h (stripEstimates h)

end SquarePacking.HypercubePacking
