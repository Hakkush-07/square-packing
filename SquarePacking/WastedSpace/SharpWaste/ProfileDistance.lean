module

public import SquarePacking.WastedSpace.SharpWaste.TraceCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reducing the affine error to a single profile

Once a candidate constant is fixed, a function of the transverse
coordinate alone majorizes the error at every point in the smaller
square. Its integral costs the variation plus the profile discrepancy.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {ι : Type*} {tile : ι → UnitSquare} {M e : ℝ}

/-- L¹ distance from the longitudinal mean on the larger square to
a prescribed constant, tested on the middle transverse interval. -/
def profileDistance (F : Point → ℂ) (M : ℝ) (c : ℂ) : ℝ :=
  ∫ x in spanI (2 * M), ‖lineProfile F (3 * M) x - c‖

theorem integrable_profile_distance {F : Point → ℂ} (hf : Measurable F)
    (hu : ∀ p, ‖F p‖ = 1) (hm : 0 < M) (c : ℂ) :
    IntegrableOn (fun x => ‖lineProfile F (3 * M) x - c‖) (spanI (2 * M)) := by
  apply (integrableOn_const (C := 1 + ‖c‖) measure_Icc_lt_top.ne).mono'
    ((measurable_lineProfile hf _).sub measurable_const).norm.aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_sub_le ..).trans (add_le_add (norm_lineProfile_le (by positivity) hu x) le_rfl)

theorem scaled_coord_mem (frame : UnitSquare) (he : 0 < e) {p : Point}
    (hp : p ∈ box frame.center (M / e)) :
    e * (frame.coord p).1 ∈ spanI (2 * M) ∧ e * (frame.coord p).2 ∈ spanI (2 * M) := by
  have h := coord_in_double_box frame hp
  simp only [mem_box_iff, Prod.fst_zero, Prod.snd_zero, sub_zero] at h
  have aux {u : ℝ} (hu : |u| ≤ 2 * (M / e)) : e * u ∈ spanI (2 * M) := by
    apply abs_le.mp
    rw [abs_mul, abs_of_pos he]
    apply (mul_le_mul_of_nonneg_left hu he.le).trans_eq
    rw [mul_left_comm, mul_div_cancel₀ _ he.ne']
  exact ⟨aux h.1, aux h.2⟩

theorem trace_majorant_of_measurable
    (frame : UnitSquare)
    (meas : Measurable (rotatedPhase tile frame .vertical))
    (hm : 0 < M) (he : 0 < e) {B : ℝ → ℝ}
    (var : VariationBound (rotatedPhase tile frame .vertical) (3 * M / e) B) (c : ℂ) :
    let F := scaledPhase (rotatedPhase tile frame .vertical) e
    ∃ g : ℝ → ℝ, IntegrableOn g (spanI (2 * M)) ∧ (∀ x, 0 ≤ g x) ∧
      (∫ x in spanI (2 * M), g x) ≤ e * (∫ x in spanI (3 * M / e), B x) +
        profileDistance F M c ∧
      ∀ p ∈ box frame.center (M / e), affineError tile frame c p ≤ g (e * (frame.coord p).1) := by
  intro F
  have mf : Measurable F := measurable_scaledPhase meas _
  have uf (p) : ‖F p‖ = 1 := norm_rotatedPhase ..
  have sub : spanI (2 * M) ⊆ spanI (3 * M) := Icc_subset_Icc (by linarith) (by linarith)
  have scaled := var.scale he (by positivity)
  have ib := scaled.integrable.mono_set sub
  have ip := integrable_profile_distance mf uf hm c
  refine ⟨fun x => B (x / e) + ‖lineProfile F (3 * M) x - c‖, ib.add ip,
    fun x => add_nonneg (var.nonneg _) (norm_nonneg _), ?_, ?_⟩
  · rw [integral_add ib ip, profileDistance]
    apply add_le_add _ le_rfl
    apply (setIntegral_mono_set scaled.integrable (ae_of_all _ scaled.nonneg)
      (Filter.Eventually.of_forall sub)).trans_eq
    exact integral_span_div B he (by positivity)
  · intro p hp
    obtain ⟨hx, hy⟩ := scaled_coord_mem frame he hp
    have est := scaled.profile (by positivity) mf uf (sub hx) (sub hy)
    simp only [scaledPhase, mul_div_cancel_left₀ _ he.ne', Prod.mk.eta] at est
    simp only [affineError_eq, mul_div_cancel_left₀ _ he.ne']
    exact (norm_sub_le_norm_sub_add_norm_sub _ (lineProfile F (3 * M) (e * (frame.coord p).1))
      _).trans (add_le_add est le_rfl)

theorem exists_trace_majorant
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (frame : UnitSquare) (hm : 0 < M) (he : 0 < e) {B : ℝ → ℝ}
    (var : VariationBound (rotatedPhase tile frame .vertical) (3 * M / e) B) (c : ℂ) :
    let F := scaledPhase (rotatedPhase tile frame .vertical) e
    ∃ g : ℝ → ℝ, IntegrableOn g (spanI (2 * M)) ∧ (∀ x, 0 ≤ g x) ∧
      (∫ x in spanI (2 * M), g x) ≤ e * (∫ x in spanI (3 * M / e), B x) +
        profileDistance F M c ∧
      ∀ p ∈ box frame.center (M / e), affineError tile frame c p ≤ g (e * (frame.coord p).1) :=
  trace_majorant_of_measurable frame (measurable_rotatedPhase hd frame _) hm he var c

end SquarePacking.WastedSpace.SharpWaste
