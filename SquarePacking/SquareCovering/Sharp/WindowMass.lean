module

public import SquarePacking.SquareCovering.Sharp.Residual
public import SquarePacking.WastedSpace.SharpWaste.ComponentMaximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Excess in a moving window, with each extra tile counted separately -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s l r a b : ℝ}
  {d : TransportDirection} {v : Point → ℝ}

theorem density_mono (t : Fin n → UnitSquare) (L : ℝ) {u w : ℝ} (h : u ≤ w) (p : Point) :
    density t L u p ≤ density t L w p :=
  ENNReal.toReal_mono (localMass_ne_top _ _ _ _) (Finset.sum_le_sum fun _ _ =>
    measure_mono (inter_subset_inter (disk_mono _ h) Subset.rfl))

theorem ContainsMass.le {p : Point} {U : Fin n → Set Point}
    (h : ContainsMass t L U p) {E : ℝ} (ne : 0 ≤ E)
    (size : (∑ i, volume (U i)) ≤ ENNReal.ofReal E) : density t L 12 p ≤ E := by
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((show localMass t L 12 p ≤ ∑ i, volume (U i) from
      Finset.sum_le_sum fun i _ => measure_mono (h i)).trans size)).trans_eq
  exact ENNReal.toReal_ofReal ne

private theorem inside_buffer {p z : Point} (hp : p ∈ disk (d.physical z) 12) :
    d.physical.symm p ∈ disk z 60 := by
  obtain ⟨hx, hy⟩ := disk_coord hp
  let c := Complex.equivRealProdCLM.symm
  change dist (c (d.physical.symm p)) (c z) < 60
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  change |(d.physical.symm p).1 - z.1| + |(d.physical.symm p).2 - z.2| < 60
  have bound : |p.1 - (d.physical z).1| + |p.2 - (d.physical z).2| < 60 := by linarith
  cases d
  · exact bound
  · rw [add_comm]
    exact bound

/-- Pull the disk estimate back to each sheet, in either choice of section
coordinates. The sum, rather than just the volume of the union, is controlled. -/
theorem window_mass (t : Fin n → UnitSquare) (L : ℝ) (d : TransportDirection)
    (F : TransverseFlow v s) (vel : ∀ p, ‖v p‖ ≤ 1)
    (ab : a ≤ b) (time : l + 2 ≤ r)
    (wide : ∀ u ∈ Icc l r, F.position u a + 3 ≤ F.position u b) :
    let E := Restart.swept F (density t L 200 ∘ d.physical) a b l r
    ∃ U : Fin n → Set Point, (∀ i, MeasurableSet (U i)) ∧
      (∑ i, volume (U i)) ≤ ENNReal.ofReal E ∧
      ∀ z ∈ sweptRegion F a b l r, ContainsMass t L U (d.physical z) := by
  intro E
  let S := sweptRegion F a b l r
  let H := fun i => d.physical ⁻¹' remainder t L i
  have lr : l ≤ r := by linarith
  have mh (i) : MeasurableSet (H i) :=
    (measurable_remainder t L i).preimage d.physical.continuous.measurable
  choose V mv size near using fun i => buffered_holes F vel ab time wide (mh i)
  let U := fun i => d.physical.symm ⁻¹' V i
  refine ⟨U, fun i => (mv i).preimage d.physical.symm.continuous.measurable, ?_, ?_⟩
  · have vol (i) : volume (U i) = volume (V i) := by
      rw [← d.volume_preimage_physical (U i)]
      simp [U, Set.preimage_preimage]
    have one (i) : volume (U i) ≤ ∫⁻ z in S, localWaste (H i) 200 z := by
      rw [vol]
      apply (size i).trans_eq
      rw [← swept_integral F (continuous_hole_charge (H i) 200)
        (fun _ => ENNReal.toReal_nonneg) ab lr]
      simp only [ENNReal.ofReal_toReal (localWaste_ne_top _ _ _), S]
    apply (Finset.sum_le_sum fun i _ => one i).trans_eq
    rw [← lintegral_finsetSum _ (fun i _ => measurable_localWaste (H i) 200)]
    unfold E
    rw [← swept_integral F ((continuous_density t L 200).comp d.physical.continuous)
      (fun _ => ENNReal.toReal_nonneg) ab lr]
    apply lintegral_congr
    intro z
    rw [Function.comp_apply, density, ENNReal.ofReal_toReal (localMass_ne_top _ _ _ _)]
    simp only [H, d.localWaste_preimage_physical, localMass]
  intro z hz i p hit
  exact near i z hz ⟨inside_buffer hit.1, by simpa only [H, mem_preimage,
    LinearIsometryEquiv.apply_symm_apply] using hit.2⟩

end SquarePacking.SquareCovering.Sharp
