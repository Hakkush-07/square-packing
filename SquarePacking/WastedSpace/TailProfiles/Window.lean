module

public import SquarePacking.WastedSpace.TailProfiles.Projections
public import SquarePacking.WastedSpace.TailProfiles.Bands
public import SquarePacking.Fourier.DiagonalEstimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A smooth mask for the tiles in a single band -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace SquarePacking.WastedSpace.TailProfiles

variable {L s x : ℝ} {n : ℕ}

def window (s x : ℝ) : ℝ :=
  saturationBump (x / s ^ 2) - saturationBump (x / (s ^ 2 / 8))

def selected (s x : ℝ) := s ^ 2 / 8 ≤ x ∧ x ≤ 2 * s ^ 2

instance : Decidable (selected s x) := by unfold selected; infer_instance

def slope (s x : ℝ) := if selected s x then x else 0

def weights (P : Packing (Fin n) L L) (s : ℝ) (i : Fin n) :=
  (P.tile i).inclination ^ 2 * window s (P.tile i).inclination

def mask (P : Packing (Fin n) L L) (s : ℝ) := P.phaseEnergyMeasure (weights P s)

private theorem top {y : ℝ} (yp : 0 < y) (hx : 0 ≤ x) (h : x ≤ y) :
    saturationBump (x / y) = 1 := by
  apply saturationBump.one_of_mem_closedBall
  change dist _ 0 ≤ 1
  rwa [Real.dist_0_eq_abs, abs_of_nonneg (div_nonneg hx yp.le), div_le_one yp]

private theorem bottom {y : ℝ} (yp : 0 < y) (h : 2 * y ≤ x) :
    saturationBump (x / y) = 0 := by
  apply saturationBump.zero_of_le_dist
  have : 0 ≤ x := by linarith
  change 2 ≤ dist _ 0
  rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity : 0 ≤ x / y), le_div_iff₀ yp]
  exact h

theorem window_range (sp : 0 < s) (hx : 0 ≤ x) : window s x ∈ Icc (0 : ℝ) 1 := by
  unfold window
  refine ⟨sub_nonneg.mpr ?_, (sub_le_self _ saturationBump.nonneg).trans saturationBump.le_one⟩
  by_cases le : x ≤ s ^ 2
  · rw [top (by positivity) hx le]
    exact saturationBump.le_one
  rw [bottom (by positivity) (by linarith [sq_nonneg s] : 2 * (s ^ 2 / 8) ≤ x)]
  exact saturationBump.nonneg

theorem window_support (sp : 0 < s) (hx : 0 ≤ x) (h : ¬selected s x) : window s x = 0 := by
  unfold selected at h
  unfold window
  rcases not_and_or.mp h with h | h
  · rw [top (by positivity) hx (by linarith [sq_nonneg s] : x ≤ s ^ 2),
      top (by positivity) hx (not_le.mp h).le, sub_self]
  rw [bottom (by positivity) (not_le.mp h).le, bottom (by positivity)
    (by linarith [sq_nonneg s] : 2 * (s ^ 2 / 8) ≤ x), sub_self]

theorem slope_cap (s x : ℝ) : 0 ≤ slope s x ∧ slope s x ≤ 2 * s ^ 2 := by
  unfold slope
  split
  · next h => exact ⟨le_trans (by positivity) h.1, h.2⟩
  · exact ⟨le_rfl, by positivity⟩

theorem wpos (P : Packing (Fin n) L L) (sp : 0 < s) (i : Fin n) : 0 ≤ weights P s i :=
  mul_nonneg (sq_nonneg _) (window_range sp (P.tile i).inclination_nonneg).1

theorem selected_mass (P : Packing (Fin n) L L) (sp : 0 < s) :
    s ^ 4 / 16 * population P s ≤ ∑ i, weights P s i := by
  rw [population, Packing.tiltBand, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i _
  split
  · next h =>
      rw [weights, window, top (by positivity) (P.tile i).inclination_nonneg h.2,
        bottom (by positivity) (by linarith [h.1] :
          2 * (s ^ 2 / 8) ≤ (P.tile i).inclination), sub_zero, mul_one]
      linarith only [pow_le_pow_left₀ (by positivity) h.1.le 2]
  exact wpos P sp _

theorem mask_le (P : Packing (Fin n) L L) (sp : 0 < s) {T : ℝ}
    (le : 2 * s ^ 2 ≤ T / P.waste) : mask P s ≤ P.smallPhaseMeasure T := by
  apply le_trans _ (P.cutoffPhaseMeasure_le_small (sq_pos_of_pos sp) le)
  exact P.phaseEnergyMeasure_mono fun i => mul_le_mul_of_nonneg_left
    (sub_le_self _ saturationBump.nonneg) (sq_nonneg _)

theorem spread_le {a s T : ℝ} {n : ℕ} (P : Packing (Fin n) a a)
    (sp : 0 < s) (le : 2 * s ^ 2 ≤ T / P.waste) (p : Point) :
    ENNReal.ofReal (P.spreadDensity (weights P s) p) ≤
      ENNReal.ofReal (P.normalizedDensity T p) := by
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply P.weightDensity_mono
  intro i
  dsimp only [weights]
  split
  · exact mul_le_of_le_one_right (sq_nonneg _) (window_range sp (P.tile i).inclination_nonneg).2
  · next h =>
    rw [window_support sp (P.tile i).inclination_nonneg (fun h' => h (h'.2.trans le)), mul_zero]

/-- A line envelope valid both on the board and in the rescaled detector. -/
theorem lines (P : Packing (Fin n) L L) (hl : 0 ≤ L) (s : ℝ)
    (d : TransportDirection) {c : ℝ} (cp : 0 < c) :
    ∃ m : ℝ → ℝ≥0∞, Measurable m ∧ (∫⁻ y, m y) ≤ ENNReal.ofReal (projection P s / c) ∧
      ∀ p : Point, ∀ i, c • d.physical p ∈ (P.pinwheelCompletion i).openTile →
        selected s (P.pinwheelCompletion i).inclination → ENNReal.ofReal (s ^ 2) ≤ m p.2 := by
  let tile := P.pinwheelCompletion
  let axis := fun p : Point => (d.physical.symm p).2
  let f := lineInclination tile axis
  let g := fun y => mark s (f y)
  have hd := P.pinwheelCompletion_disjoint hl hl
  have vol := P.volume_pinwheelCompletion_uncovered hl
  obtain ⟨_, _, bound⟩ := exists_lineInclination_budget.{0}
  obtain ⟨ix, iy, _⟩ := bound _ tile hd _ (isCompact_Icc.prod isCompact_Icc)
    P.pinwheelCompletion_tilted (ne_top_of_le_ne_top ENNReal.ofReal_ne_top vol.le)
  have mf := measurable_lineInclination tile hd
    (ha := continuous_snd.comp d.physical.symm.continuous)
  have int : Integrable f := by
    cases d
    · exact iy
    · exact ix
  have mg : Measurable g :=
    Measurable.ite (measurableSet_le measurable_const (measurable_const.mul mf))
      measurable_const measurable_const
  have ig : Integrable g := by
    apply (int.const_mul 8).mono' mg.aestronglyMeasurable
    filter_upwards with y
    have fp : 0 ≤ f y := lineInclination_nonneg ..
    rw [Real.norm_eq_abs, abs_of_nonneg (mark_nonneg ..)]
    unfold mark
    split <;> first | assumption | positivity
  have mass : (∫ y, g y) ≤ projection P s := by
    unfold projection
    cases d
    · exact le_add_of_nonneg_left (integral_nonneg fun _ => mark_nonneg ..)
    · exact le_add_of_nonneg_right (integral_nonneg fun _ => mark_nonneg ..)
  refine ⟨fun y => ENNReal.ofReal (g (c • y)),
    (mg.comp (continuous_id.const_smul c).measurable).ennreal_ofReal, ?_, ?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal (ig.comp_smul cp.ne')
      (ae_of_all _ fun y => mark_nonneg ..),
      Measure.integral_comp_smul_of_nonneg volume g c (hR := cp.le),
      Module.finrank_self, pow_one, smul_eq_mul, ← div_eq_inv_mul]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right mass cp.le)
  · intro p i hi sel
    have b := inclination_le_lineInclination tile axis ((tile i).openTile_subset_closedTile hi)
    have e : axis (c • d.physical p) = c • p.2 := by simp [axis]
    rw [e] at b
    have le : s ^ 2 ≤ 8 * f (c • p.2) := by
      change _ ≤ 8 * lineInclination tile axis _
      linarith only [sel.1, b]
    simp only [g, mark, ite_eq_left le, le_refl]

end SquarePacking.WastedSpace.TailProfiles
