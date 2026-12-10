module

public import SquarePacking.HypercubePacking.LocalWaste
public import SquarePacking.HypercubePacking.SquareExtraction
import Mathlib.MeasureTheory.Measure.Real

/-! # Counting inscribed squares and charging excess area to unused volume -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.HypercubePacking

open scoped Classical in
section

variable {m : ℕ} {ι : Type*} [Fintype ι] {x : ℝ}

/-- Good tiles contribute a unit square. The area in excess of those squares is
charged to unused volume in a neighborhood of each tile. -/
structure FaceCharges (P : Packing (m + 2) ι x) (r : Point m) (L J : ℝ) where
  good : Finset ι
  square : good → SquarePacking.UnitSquare
  square_subset (i : good) : (square i).closedTile ⊆ faceSection r (P.tile i).closedTile
  localWaste : ι → ℝ
  area_le (i : ι) : volume.real (faceSection r (P.tile i).closedTile) ≤
    (if i ∈ good then 1 else 0) + L * localWaste i
  total_le : ∑ i, localWaste i ≤ J * volume.real P.uncovered

omit [Fintype ι] in
private theorem disjoint_extracted {P : Packing (m + 2) ι x} {r : Point m}
    (hr : volume (faceSection r P.tileBoundaries) = 0)
    {i j : ι} (hij : i ≠ j) {s t : SquarePacking.UnitSquare}
    (hs : s.closedTile ⊆ faceSection r (P.tile i).closedTile)
    (ht : t.closedTile ⊆ faceSection r (P.tile j).closedTile) : Disjoint s.openTile t.openTile := by
  by_contra h
  have hpos := (s.isOpen_openTile.inter t.isOpen_openTile).measure_pos
    (volume : Measure SquarePacking.Point) (Set.not_disjoint_iff_nonempty_inter.mp h)
  have hsub : s.openTile ∩ t.openTile ⊆ faceSection r P.tileBoundaries := by
    rintro p ⟨h₁,h₂⟩
    have hi := hs (s.openTile_subset_closedTile h₁)
    have hj := ht (t.openTile_subset_closedTile h₂)
    by_cases hio : faceCoordinates m (r,p) ∈ (P.tile i).openTile
    · exact mem_iUnion.mpr ⟨j, hj, fun hjo => Set.disjoint_left.mp (P.disjoint hij) hio hjo⟩
    · exact mem_iUnion.mpr ⟨i, hi, hio⟩
  exact (ne_of_gt (hpos.trans_le (measure_mono hsub))) hr

theorem FaceCharges.planar_waste_le {P : Packing (m + 2) ι x} {r : Point m} {L J : ℝ}
    (D : FaceCharges P r L J) (hL : 0 ≤ L) (hx : 0 ≤ x) (hr : r ∈ container m x)
    (hb : volume (faceSection r P.tileBoundaries) = 0) :
    SquarePacking.minimumWaste x ≤ volume.real (faceSection r P.uncovered) +
      L * J * volume.real P.uncovered := by
  classical
  have sub (i : ι) : faceSection r (P.tile i).closedTile ⊆ rect x x := by
    rw [← faceSection_container hr]
    exact preimage_mono (P.contained i)
  let squares : SquarePacking.Packing D.good x x :=
    ⟨D.square, fun i => (D.square_subset i).trans (sub i),
      fun i j hij => disjoint_extracted hb (Subtype.val_injective.ne hij)
        (D.square_subset i) (D.square_subset j)⟩
  have hG : D.good.card ≤ SquarePacking.packingNumber x x := by
    simpa using squares.card_le_packingNumber hx hx
  let U := faceSection r P.uncovered
  let S (i : ι) := faceSection r (P.tile i).closedTile
  have hcover : rect x x ⊆ U ∪ ⋃ i, S i := by
    intro p hp
    rw [← faceSection_container hr] at hp
    by_cases h : faceCoordinates m (r,p) ∈ ⋃ i, (P.tile i).openTile
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨i,(P.tile i).openTile_subset_closedTile hi⟩)
    · exact Or.inl ⟨hp,h⟩
  have hU : U ⊆ rect x x := by
    rw [← faceSection_container hr]
    exact preimage_mono sdiff_subset
  have hfinite : volume (U ∪ ⋃ i, S i) ≠ ∞ :=
    (measure_mono (union_subset hU (iUnion_subset sub))).trans_lt
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top |>.ne
  have harea := (measureReal_mono (μ := volume) hcover hfinite).trans
    ((measureReal_union_le U (⋃ i, S i)).trans
      (add_le_add_right (measureReal_iUnion_fintype_le S) _))
  have hrect : volume.real (rect x x) = x * x := by
    simp [measureReal_def, SquarePacking.Packing.volume_rect hx,
      ENNReal.toReal_ofReal (mul_nonneg hx hx)]
  rw [hrect] at harea
  have hcharges := Finset.sum_le_sum (s := Finset.univ) fun i _ => D.area_le i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter] at hcharges
  have hc := mul_le_mul_of_nonneg_left D.total_le hL
  have hGr : (D.good.card : ℝ) ≤ SquarePacking.packingNumber x x := by exact_mod_cast hG
  unfold SquarePacking.minimumWaste
  dsimp [S,U] at harea
  linarith only [harea,hcharges,hc,hGr]

/-- The local square-extraction and gap estimates suffice with constants uniform
in the side and the packing. Fubini supplies the required regular plane. -/
theorem waste_transfer_of_face_charges {L J : ℝ} (hL : 0 ≤ L) (hJ : 0 ≤ J)
    (H : ∀ (x : ℝ), 1 ≤ x → ∀ (n : ℕ) (P : Packing (m + 2) (Fin n) x)
      (r : Point m), r ∈ faceWindow m → Nonempty (FaceCharges P r L J)) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 1 ≤ x → C * SquarePacking.minimumWaste x ≤ minimumWaste (m + 2) x := by
  let K : ℝ := 2 ^ m + L * J
  have hK : 0 < K := add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hL hJ)
  refine ⟨K⁻¹, inv_pos.mpr hK, fun x hx => ?_⟩
  obtain ⟨P⟩ := packingNumber_attained (m + 2) x
  obtain ⟨r, hr, hb, hw⟩ := P.exists_faceSection_le (show 0 ≤ x by linarith)
  obtain ⟨D⟩ := H x hx _ P r hr
  have hrx : r ∈ container m x :=
    ⟨fun i => le_trans (by norm_num : (0 : ℝ) ≤ 1/4) (hr.1 i),
      fun i => (hr.2 i).trans (by change (3/4 : ℝ) ≤ x; linarith)⟩
  have hp := D.planar_waste_le hL (by linarith) hrx hb
  rw [P.volumeReal_uncovered (by linarith)] at hp
  simp only [Fintype.card_fin] at hp hw
  rw [inv_mul_eq_div, div_le_iff₀ hK]
  dsimp [minimumWaste,K]
  linarith only [hp,hw]

/-- Estimates for individual tiles on a plane. A good tile supplies one exact
unit square. Every tile can charge excess area to the unused volume in its
own fixed-size neighborhood. -/
structure LocalFaceEstimates (P : Packing (m + 2) ι x) (r : Point m) (L R : ℝ) where
  good : Finset ι
  square : good → SquarePacking.UnitSquare
  square_subset (i : good) : (square i).closedTile ⊆ faceSection r (P.tile i).closedTile
  area_le (i : ι) : volume.real (faceSection r (P.tile i).closedTile) ≤
    (if i ∈ good then 1 else 0) + L * volume.real (centerBox (P.tile i).center R ∩ P.uncovered)

omit [Fintype ι] in
/-- A quantitative gap below each nearly aligned tile pays for its projection
error. A uniform gap next to each other tile pays for its entire section. -/
theorem localFaceEstimates_of_gaps {A R η : ℝ} (hA : 0 ≤ A) (hη : 0 < η)
    (P : Packing (m + 2) ι x) (r : Point m) (good : Finset ι)
    (fit : ∀ i : good, ∃ (a b : Fin (m + 2)) (c : SquarePacking.Point),
      a ≠ b ∧
      (∀ k, k ≠ a → k ≠ b → |(P.tile i).coord (faceCoordinates m (r, c)) k| +
        (1 + 2 * (P.tile i).centerError r c a b) *
          (|(P.tile i).faceX k| + |(P.tile i).faceY k|) ≤ 1 / 2) ∧
      (P.tile i).transverseEnergy a b ≤ 1 / 2 ∧ (P.tile i).transverseEnergy a b ≤
        A * volume.real (centerBox (P.tile i).center R ∩ P.uncovered))
    (gap : ∀ i ∉ good, (faceSection r (P.tile i).closedTile).Nonempty →
      η ≤ volume.real (centerBox (P.tile i).center R ∩ P.uncovered)) :
    Nonempty (LocalFaceEstimates P r (max (2 * A) ((m + 2 : ℕ) / η)) R) := by
  classical
  let U (i : ι) := volume.real (centerBox (P.tile i).center R ∩ P.uncovered)
  let L : ℝ := max (2 * A) ((m + 2 : ℕ) / η)
  have hU (i) : 0 ≤ U i := ENNReal.toReal_nonneg
  have within (i : good) : ∃ s : SquarePacking.UnitSquare,
      s.closedTile ⊆ faceSection r (P.tile i).closedTile ∧
      volume.real (faceSection r (P.tile i).closedTile) ≤ 1 + L * U i := by
    obtain ⟨a, b, c, hab, hw, he, hu⟩ := fit i
    obtain ⟨s, hs⟩ := (P.tile i).exists_inscribed_square_near_face r c hab he hw
    refine ⟨s, hs, ((P.tile i).faceSection_area_le r hab he).trans ?_⟩
    have hk := mul_le_mul_of_nonneg_right (le_max_left (2 * A) ((m + 2 : ℕ) / η)) (hU i)
    change _ ≤ A * U i at hu
    change _ ≤ L * U i at hk
    linarith only [hu, hk]
  choose sq hs ha using within
  refine ⟨⟨good, sq, hs, fun i => ?_⟩⟩
  change _ ≤ (if i ∈ good then 1 else 0) + L * U i
  by_cases hi : i ∈ good
  · simpa [hi] using ha ⟨i, hi⟩
  simp only [hi, ↓reduceIte, zero_add]
  rcases (faceSection r (P.tile i).closedTile).eq_empty_or_nonempty with he | he
  · rw [he, measureReal_empty]
    exact mul_nonneg ((by positivity : 0 ≤ 2 * A).trans (le_max_left ..)) (hU i)
  have hg : η ≤ U i := gap i hi he
  apply ((P.tile i).faceSection_area_le_dimension r).trans
  calc
    ((m + 2 : ℕ) : ℝ) = ((m + 2 : ℕ) / η) * η := (div_mul_cancel₀ _ hη.ne').symm
    _ ≤ _ := mul_le_mul (le_max_right ..) hg hη.le
      ((by positivity : 0 ≤ 2 * A).trans (le_max_left ..))

/-- The local estimates imply a uniform comparison with planar waste. The
overlap factor is bounded using the actual volume-one tiles of the packing. -/
theorem waste_transfer_of_local_wall_estimates {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (H : ∀ (x : ℝ), 1 ≤ x → ∀ (n : ℕ) (P : Packing (m + 2) (Fin n) x)
      (r : Point m), r ∈ faceWindow m → Nonempty (LocalFaceEstimates P r L R)) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 1 ≤ x → C * SquarePacking.minimumWaste x ≤ minimumWaste (m + 2) x := by
  let J : ℝ := (2 * (R + Real.sqrt (m + 2 : ℕ) / 2)) ^ (m + 2)
  apply waste_transfer_of_face_charges hL (show 0 ≤ J by dsimp [J]; positivity)
  intro x hx n P r hr
  obtain ⟨D⟩ := H x hx n P r hr
  exact ⟨⟨D.good, D.square, D.square_subset,
    fun i => volume.real (centerBox (P.tile i).center R ∩ P.uncovered),
    D.area_le, P.sum_localWaste_le hR⟩⟩

end

end SquarePacking.HypercubePacking
