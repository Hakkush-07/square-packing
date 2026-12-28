module

public import SquarePacking.WastedSpace.SharpWaste.ResetLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Continuity and total mass of the hole charge

Moving a disk changes its intersection with the holes by at most
the area of an annulus. No regularity of the hole boundary is needed.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

open Filter Topology

private theorem disk_change (U : Set Point) (r : ℝ) (p q : Point) :
    let d := dist (Complex.equivRealProdCLM.symm p) (Complex.equivRealProdCLM.symm q)
    (localWaste U r p).toReal - (localWaste U r q).toReal ≤
      (diskArea (r + d)).toReal - (diskArea r).toReal := by
  intro d
  have sub : (disk p r ∩ U) \ (disk q r ∩ U) ⊆ disk q (r + d) \ disk q r := by
    rintro x ⟨⟨hp, hx⟩, hn⟩
    refine ⟨?_, fun hq => hn ⟨hq, hx⟩⟩
    let c := Complex.equivRealProdCLM.symm
    exact (dist_triangle (c x) (c p) (c q)).trans_lt (add_lt_add_left hp _)
  have fin : volume (disk q (r + d)) ≠ ⊤ := by simp
  have incl := disk_mono q (show r ≤ r + d from le_add_of_nonneg_right dist_nonneg)
  have est := measureReal_mono (μ := volume) sub
    (ne_top_of_le_ne_top fin (measure_mono sdiff_subset))
  rw [measureReal_sdiff incl (measurableSet_disk q r) fin, measureReal_def, measureReal_def,
    measureReal_def, volume_disk, volume_disk] at est
  exact (le_measureReal_sdiff (μ := volume) (s₁ := disk p r ∩ U)
    (show volume (disk q r ∩ U) ≠ ⊤ from localWaste_ne_top U r q)).trans est

theorem continuous_hole_charge (U : Set Point) (r : ℝ) :
    Continuous (fun p => (localWaste U r p).toReal) := by
  let c := Complex.equivRealProdCLM.symm
  have area : Continuous (fun x => (diskArea x).toReal) := by
    simp only [diskArea, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal']
    fun_prop
  apply continuous_iff_continuousAt.mpr
  intro p
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h : Continuous (fun q => (diskArea (r + dist (c q) (c p))).toReal -
      (diskArea r).toReal) :=
    (area.comp (continuous_const.add (c.continuous.dist continuous_const))).sub continuous_const
  have lim := h.tendsto p
  simp only [dist_self, add_zero, sub_self] at lim
  apply squeeze_zero (fun _ => dist_nonneg) _ lim
  intro q
  rw [Real.dist_eq, abs_le]
  have rev := disk_change U r p q
  dsimp only at rev
  rw [dist_comm] at rev
  exact ⟨by linarith only [rev], disk_change U r q p⟩

def windowDensity {ι : Type*} (tile : ι → UnitSquare) (p : Point) : ℝ :=
  (localWaste (⋃ i, (tile i).closedTile)ᶜ 200 p).toReal

theorem wasteAt_le_windowDensity {ι : Type*} (tile : ι → UnitSquare) (p : Point) :
    wasteAt tile p ≤ windowDensity tile p :=
  ENNReal.toReal_mono (localWaste_ne_top _ 200 p)
    (measure_mono (inter_subset_inter (disk_mono _ (by norm_num)) Subset.rfl))

theorem window_density_mass {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (hl : 0 ≤ L) :
    let w := windowDensity P.pinwheelCompletion
    Integrable w ∧ (∫ p, w p) = (diskArea 200).toReal * P.waste := by
  intro w
  let U := (⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ
  have vol : volume U = ENNReal.ofReal P.waste := P.volume_pinwheelCompletion_uncovered hl
  have hm := (measurable_localWaste U 200).aemeasurable (μ := volume)
  refine ⟨integrable_toReal_of_lintegral_ne_top hm (by
    rw [lintegral_localWaste, vol]
    exact ENNReal.mul_ne_top (diskArea_ne_top _) ENNReal.ofReal_ne_top),
    ?_⟩
  rw [show (∫ p, w p) = _ from integral_toReal hm
    (ae_of_all _ fun p => (localWaste_ne_top U 200 p).lt_top),
    lintegral_localWaste, vol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (P.waste_nonneg hl hl)]

end SquarePacking.WastedSpace.SharpWaste
