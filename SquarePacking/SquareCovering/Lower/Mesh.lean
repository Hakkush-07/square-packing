module

public import SquarePacking.SquareCovering.Lower.Lines
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Total variation of the sampled orientation field -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace SquarePacking.SquareCovering

variable {n : ℕ} {t : Fin n → UnitSquare} {L : ℝ} {f : Point → ℝ}

/-- Unit pixels suffice since the local estimate holds on radius-four
disks. Keep pixels on both sides of each wall. -/
def pixel (z : ℤ × ℤ) : Point := (z.1 + 1 / 2, z.2 + 1 / 2)

def mesh (t : Fin n → UnitSquare) (L : ℝ) (z : ℤ × ℤ) :=
  ownerAngle t L (pixel z)

def jump (g : ℤ × ℤ → ℝ) (z : ℤ × ℤ) :=
  orientationDist (g z) (g (z.1 + 1, z.2)) + orientationDist (g z) (g (z.1, z.2 + 1))

def sample (t : Fin n → UnitSquare) (L : ℝ) (p : Point) :=
  mesh t L (⌊p.1⌋, ⌊p.2⌋)

theorem measurable_sample (t : Fin n → UnitSquare) (L : ℝ) : Measurable (sample t L) :=
  (measurable_of_countable (mesh t L)).comp
    (measurable_fst.floor.prodMk measurable_snd.floor)

private theorem adjacent {p : Point} {z : ℤ × ℤ} (hp : p ∈ (gridSquare z).openTile) :
    pixel z ∈ disk p 4 ∧ pixel (z.1 + 1, z.2) ∈ disk p 4 ∧
      pixel (z.1, z.2 + 1) ∈ disk p 4 := by
  rw [gridSquare_open] at hp
  obtain ⟨⟨a, b⟩, c, d⟩ := hp
  refine ⟨near_disk ?_, near_disk ?_, near_disk ?_⟩ <;>
    simp only [pixel, Int.cast_add, Int.cast_one] <;>
    rw [abs_eq_max_neg, abs_eq_max_neg] <;> grind

theorem pixel_near (p : Point) : pixel (⌊p.1⌋, ⌊p.2⌋) ∈ disk p 4 := by
  apply near_disk
  have close (x : ℝ) : |(⌊x⌋ : ℝ) + 1 / 2 - x| ≤ 1 / 2 :=
    abs_le.mpr (by constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x])
  simp only [pixel]
  linarith only [close p.1, close p.2]

namespace Control

/-- Sum over arbitrary finite sets of pixels, counting each horizontal
and vertical jump once. The bound also includes the exterior jumps. -/
theorem variation (h : Control t L f) (c : Covers t (rect L L)) (hl : 0 ≤ L)
    (s : Finset (ℤ × ℤ)) :
    ∑ z ∈ s, jump (mesh t L) z ≤ 2 * ∫ p, f p := by
  let U (z : ℤ × ℤ) := (gridSquare z).openTile
  have mu (z) : MeasurableSet (U z) := (gridSquare z).isOpen_openTile.measurableSet
  have each (z) : jump (mesh t L) z ≤ 2 * ∫ p in U z, f p := by
    have comp (p) (hp : p ∈ U z) : jump (mesh t L) z ≤ 2 * f p := by
      obtain ⟨a, b, d⟩ := adjacent hp
      rw [two_mul]
      exact add_le_add (h.compare a b (c.label hl _) (c.label hl _))
        (h.compare a d (c.label hl _) (c.label hl _))
    have bd := setIntegral_mono_on (integrableOn_const (C := jump (mesh t L) z)
      (show volume (U z) ≠ ⊤ by simp [U])) (h.integrable.const_mul 2).integrableOn (mu z) comp
    simpa only [setIntegral_const, measureReal_def, U, UnitSquare.volume_openTile,
      ENNReal.toReal_one, one_smul, integral_const_mul] using bd
  apply (Finset.sum_le_sum (s := s) fun z _ => each z).trans
  rw [← Finset.mul_sum, ← integral_biUnion_finset s (fun z _ => mu z)
    (fun _ _ _ _ ne => gridSquare_disjoint ne) (fun _ _ => h.integrable.integrableOn)]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral h.integrable
    (ae_of_all _ h.nonneg)) (by norm_num)

/-- The pixel orientation and the angle of any tile through the point
are close. No bound on the multiplicity at the point is needed. -/
theorem sample_le (h : Control t L f) (c : Covers t (rect L L)) (hl : 0 ≤ L)
    (p : Point) {i : Fin n} (hi : p ∈ (t i).closedTile) :
    orientationDist (t i).angle (sample t L p) ≤ f p := by
  exact h.compare (near_disk (by simp)) (pixel_near p) (label_tile L hi) (c.label hl _)

theorem owner_error (h : Control t L f) (c : Covers t (rect L L)) (hl : 0 ≤ L) :
    ∑ i, ∫ p in owned t L i, orientationDist (t i).angle (sample t L p) ≤ ∫ p, f p := by
  have each (i : Fin n) :
      (∫ p in owned t L i, orientationDist (t i).angle (sample t L p)) ≤
        ∫ p in owned t L i, f p := by
    let d p := orientationDist (t i).angle (sample t L p)
    have m : Measurable d := (measurable_of_countable
      (fun z => orientationDist (t i).angle (mesh t L z))).comp
        (measurable_fst.floor.prodMk measurable_snd.floor)
    have bound : d ≤ᵐ[volume.restrict (owned t L i)] f := by
      filter_upwards [ae_restrict_mem (measurable_owned t L i)] with p hp
      exact h.sample_le c hl p (owned_subset t L i hp).2
    have hi : IntegrableOn d (owned t L i) := h.integrable.integrableOn.mono'
      m.aestronglyMeasurable (by
        filter_upwards [bound] with p hp
        rw [Real.norm_of_nonneg (show 0 ≤ d p by unfold d orientationDist; positivity)]
        exact hp)
    exact integral_mono_ae hi h.integrable.integrableOn bound
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => each i).trans
  rw [c.integral_owned (fun _ => h.integrable.integrableOn)]
  exact setIntegral_le_integral h.integrable (ae_of_all _ h.nonneg)

end Control

theorem mesh_variation :
    ∃ K > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L : ℝ}, 0 ≤ L →
      Covers t (rect L L) → ∀ s : Finset (ℤ × ℤ),
      (∑ z ∈ s, jump (mesh t L) z) +
        (∑ i, ∫ p in owned t L i, orientationDist (t i).angle (sample t L p)) ≤
          K * (n - L ^ 2) := by
  obtain ⟨C, hc, bound⟩ := exists_control
  refine ⟨3 * C, by positivity, fun {n t L} hl c s => ?_⟩
  obtain ⟨f, h, cost⟩ := bound hl c
  linarith only [h.variation c hl s, h.owner_error c hl, cost]

end SquarePacking.SquareCovering
