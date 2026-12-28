module

public import SquarePacking.WastedSpace.SharpWaste.TaperShift
public import SquarePacking.WastedSpace.SharpWaste.Flatness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical characters and predicted phases

The older transport estimates divide coordinates by E² and use a cutoff
in the intrinsic phase. Undo that scaling where the tent is nonzero.
All estimates here are in physical coordinates.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

def character {ι : Type*} (tile : ι → UnitSquare) (d : TransportDirection) (z : Point) : ℂ :=
  axialPhase (d.sectionTile ∘ tile) (d.physical.symm z)

theorem norm_character {ι : Type*} (tile : ι → UnitSquare) (d : TransportDirection) (z : Point) :
    ‖character tile d z‖ = 1 := norm_axialPhase ..

theorem sections_disjoint {ι : Type*} {tile : ι → UnitSquare}
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (d : TransportDirection) :
    Pairwise fun i j => Disjoint ((d.sectionTile ∘ tile) i).openTile
      ((d.sectionTile ∘ tile) j).openTile := by
  intro i j hij
  simp only [Function.comp_apply, TransportDirection.openTile_sectionTile]
  exact (hd hij).preimage _

theorem measurable_character {ι : Type*} {tile : ι → UnitSquare}
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (d : TransportDirection) : Measurable (character tile d) :=
  (measurable_axialPhase (sections_disjoint hd d)).comp d.physical.symm.continuous.measurable

variable {n : ℕ} {L : ℝ} {P : Packing (Fin n) L L} {u T : ℝ}

theorem character_phase_eq (hl : 0 ≤ L) (hs : 8 * u ≤ slopeCutoffAngle) (d : TransportDirection)
    {z : Point} (hz : taper P u z ≠ 0) :
    character P.pinwheelCompletion d z = d.phase P.pinwheelCompletion (d.physical.symm z) := by
  obtain ⟨i, hi⟩ : ∃ i, z ∈ (P.tile i).openTile := by
    by_contra! h
    exact hz (P.weightDensity_of_outside _ h)
  have low : (P.tile i).inclination ≤ 8 * u := by
    by_contra! h
    have zero : P.smallAngleDensity (8 * u) z = 0 := by
      rw [Packing.smallAngleDensity, P.weightDensity_of_mem _ hi, ite_eq_right h.not_ge]
    exact hz (le_antisymm ((taper_le P u z).trans_eq zero) (taper_nonneg P u z))
  let tile := P.pinwheelCompletion
  have hd := P.pinwheelCompletion_disjoint hl hl
  have mem : d.physical.symm z ∈ (d.sectionTile (tile (.inl i))).openTile := by
    rw [d.openTile_sectionTile, mem_preimage, LinearIsometryEquiv.apply_symm_apply]
    exact hi
  rw [character, d.phase_on_interior _ hd mem,
    ite_eq_left (show (P.pinwheelCompletion (.inl i)).inclination ≤ slopeCutoffAngle from
      low.trans hs)]
  exact axialPhase_interior (sections_disjoint hd d) (i := .inl i) mem

theorem unscale_error (he : 0 < P.waste) (hT : T / P.waste = 8 * u)
    {f : Point → ℝ} (nf : ∀ p, 0 ≤ f p)
    {D : Point → ℂ} (matchD : ∀ p, taper P u (P.waste ^ 2 • p) ≠ 0 →
      f (P.waste ^ 2 • p) = ‖D p‖)
    {B : ℝ} (hb : 0 ≤ B)
    (cost : (∫⁻ p, ENNReal.ofReal (P.normalizedDensity T p) * ‖D p‖ₑ) ≤ ENNReal.ofReal B) :
    (∫ z, taper P u z * f z) ≤ B * P.waste ^ 2 := by
  let L := P.waste ^ 2
  have hp : 0 < L := sq_pos_of_pos he
  let g := rescaleField L L (fun z => taper P u z * f z)
  have le : (∫ p, g p) ≤ B := by
    by_cases hi : Integrable g
    · apply (ENNReal.ofReal_le_ofReal_iff hb).mp
      have nn (p) : 0 ≤ g p := mul_nonneg hp.le (mul_nonneg (taper_nonneg ..) (nf _))
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ nn)]
      apply le_trans _ cost
      apply lintegral_mono
      intro p
      by_cases hz : taper P u (L • p) = 0
      · simp [g, rescaleField, hz]
      · have step : L * taper P u (L • p) ≤ P.normalizedDensity T p := by
          unfold Packing.normalizedDensity rescaleField
          rw [hT]
          exact mul_le_mul_of_nonneg_left (taper_le ..) hp.le
        change ENNReal.ofReal (L * (taper P u (L • p) * f (L • p))) ≤ _
        rw [show f (L • p) = ‖D p‖ from matchD p hz, ← mul_assoc,
          ENNReal.ofReal_mul (mul_nonneg hp.le (taper_nonneg ..)), ofReal_norm]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal step) _
    · rw [integral_undef hi]
      exact hb
  unfold g at le
  rw [integral_rescaleField _ hp, show L / L ^ 2 = L⁻¹ by field_simp,
    ← div_eq_inv_mul, div_le_iff₀ hp] at le
  exact le

end SquarePacking.WastedSpace.SharpWaste
