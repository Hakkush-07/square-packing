module

public import SquarePacking.HypercubePacking.AlignedFace
public import SquarePacking.HypercubePacking.FaceTransfer
public import SquarePacking.HypercubePacking.WallNeighborhood

/-! # Uniform local estimates for transfer to a square face -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.HypercubePacking

/-- The local packing estimates hold on every plane in the face window.
The overlap radius and the charge per unit of unused volume depend only
on the dimension. -/
theorem exists_localFaceEstimates (m : ℕ) :
    ∃ L ≥ (0 : ℝ), ∃ R ≥ (0 : ℝ), ∀ (x : ℝ), 1 ≤ x → ∀ (n : ℕ) (P : Packing (m + 2) (Fin n) x)
      (r : Point m), r ∈ faceWindow m → Nonempty (LocalFaceEstimates P r L R) := by
  classical
  let D : ℝ := (m + 2 : ℕ)
  let R := D + 2
  let G := 8 * (4 : ℝ) ^ (m + 2 - 1)
  let A := 2 * D * G
  let ε := wallTolerance (m + 2)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨η, hη, hgap⟩ := uniform_local_wall_gap (m + 1) (wallTolerance_pos (m + 2))
  refine ⟨max (2 * A) (D / η), (by positivity : 0 ≤ 2 * A).trans (le_max_left ..),
    R, by dsimp [R]; positivity, fun x hx n P r hr => ?_⟩
  let good := Finset.univ.filter fun w =>
    ∀ l : Fin m, ∃ j, (P.tile w).wallHeight (faceNormal l) j ≤ ε
  apply localFaceEstimates_of_gaps hA hη P r good
  · intro w
    let q := P.tile w
    let U := volume.real (centerBox q.center R ∩ P.uncovered)
    have hU : 0 ≤ U := ENNReal.toReal_nonneg
    have hlocal : volume.real (centerBox q.center (D + 1) ∩ P.uncovered) ≤ U := by
      apply measureReal_mono _ ((measure_mono inter_subset_left).trans_lt
        (isCompact_Icc.measure_lt_top (μ := volume))).ne
      rintro y ⟨hy, hu⟩
      exact ⟨mem_centerBox.mpr fun k => (mem_centerBox.mp hy k).trans (by dsimp [R]; linarith), hu⟩
    choose J hJ using (Finset.mem_filter.mp w.property).2
    have hJB (l) : q.wallHeight (faceNormal l) (J l) ≤ G * U :=
      (P.wallHeight_le_localWaste hx w (faceNormal l) (J l) (hJ l)).trans
        (mul_le_mul_of_nonneg_left hlocal hG)
    obtain ⟨a, b, c, hab, hfit, he, hcharge⟩ :=
      q.fit_of_wall_heights (mul_nonneg hG hU) (P.contained w) r hr J hJ hJB
    refine ⟨a, b, c, hab, hfit, he, ?_⟩
    exact hcharge.trans_eq (by change 2 * D * (G * U) = (2 * D * G) * U; ring)
  · intro w hw hsec
    have hbad : ¬ ∀ l : Fin m, ∃ j, (P.tile w).wallHeight (faceNormal l) j ≤ ε := by
      simpa [good] using hw
    push Not at hbad
    obtain ⟨l, hl⟩ := hbad
    obtain ⟨p, hp⟩ := hsec
    apply hgap hx P w (faceNormal l) (faceCoordinates m (r, p)) hp _ (fun j => (hl j).le)
    simpa only [faceNormal, faceCoordinates_apply, Sum.elim_inl] using
      (show r l ∈ Icc (1/4 : ℝ) (3/4) from ⟨hr.1 l, hr.2 l⟩)

end SquarePacking.HypercubePacking
