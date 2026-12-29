module

public import SquarePacking.Deficiency.ColumnPitch.Totals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fixed physical costs per unit height

The incoming labels and the physical ordinates share the same
real axis. Add their costs before choosing the exceptional set. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripFlow

open WastedSpace.SharpWaste

open ColumnPitch StripCover

private theorem marginal {f : Point → ℝ} (mf : Measurable f) (fi : Integrable f) :
    let m := fun y => ∫ x, f (x, y)
    Measurable m ∧ Integrable m ∧ (∫ y, m y) = (∫ p, f p) ∧
    ∀ a b, (∫ p in Prod.snd ⁻¹' Icc a b, f p) = ∫ y in Icc a b, m y := by
  intro m
  have fp : Integrable f (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  refine ⟨mf.stronglyMeasurable.integral_prod_left'.measurable, fp.integral_prod_right,
    by rw [Measure.volume_eq_prod]; exact (integral_prod_symm _ fp).symm, ?_⟩
  intro a b
  have ms : MeasurableSet ((Prod.snd : Point → ℝ) ⁻¹' Icc a b) :=
    measurableSet_Icc.preimage measurable_snd
  rw [← integral_indicator ms, Measure.volume_eq_prod,
    integral_prod_symm _ (fp.indicator ms), ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  by_cases hy : y ∈ Icc a b
  · simp [Set.indicator, hy, m]
  simp [Set.indicator, hy]

/-- Both the enlarged local density and the missing area on the
working strip are paid by one fixed function of height. -/
theorem physical_cost :
    ∃ C > (0 : ℝ), ∀ {n k : ℕ} (P : Packing (Fin n) k k),
      ∃ D : ℝ → ℝ, Measurable D ∧ Integrable D ∧ (∀ y, 0 ≤ D y) ∧
        (∫ y, D y) ≤ C * P.waste ∧
        ∀ l u a b, buffer l u ⊆ Icc a b →
          density P l u ≤ (∫ y in Icc a b, D y) ∧
          holeArea P (Icc l u) ≤ ∫ y in Icc a b, D y := by
  refine ⟨(diskArea 200).toReal + 1, by positivity, ?_⟩
  intro n k P
  let w := windowDensity P.pinwheelCompletion
  let v := P.uncovered.indicator fun _ => (1 : ℝ)
  let f := fun p => w p + v p
  have nk := Nat.cast_nonneg (α := ℝ) k
  have vol := P.volume_uncovered nk
  have ms : MeasurableSet P.uncovered := (measurableSet_Icc.prod measurableSet_Icc).diff
    (MeasurableSet.iUnion fun i => (P.tile i).isClosed_closedTile.measurableSet)
  have iv : Integrable v :=
    (integrableOn_const (vol.trans_ne ENNReal.ofReal_ne_top)).integrable_indicator ms
  obtain ⟨iw, mass⟩ := window_density_mass P nk
  have cw : Continuous w := continuous_hole_charge _ 200
  have nw (p) : 0 ≤ w p := ENNReal.toReal_nonneg
  have nv (p) : 0 ≤ v p := indicator_nonneg (fun _ _ => zero_le_one) p
  have nn (p) : 0 ≤ f p := add_nonneg (nw p) (nv p)
  have fi : Integrable f := iw.add iv
  have mf : Measurable f := cw.measurable.add (measurable_const.indicator ms)
  obtain ⟨m, i, eq, bands⟩ := marginal mf fi
  refine ⟨_, m, i, fun y => integral_nonneg fun x => nn (x, y), ?_, ?_⟩
  · rw [eq]
    unfold f w v
    rw [integral_add iw iv, mass, integral_indicator ms, setIntegral_const, smul_eq_mul,
      measureReal_def, vol, ENNReal.toReal_ofReal (P.waste_nonneg nk nk)]
    exact le_of_eq (by ring)
  intro l u a b inc
  rw [← bands]
  constructor
  · have sub : Icc (0 : ℝ) k ×ˢ buffer l u ⊆ Prod.snd ⁻¹' Icc a b := fun _ h => inc h.2
    exact (integral_mono iw.integrableOn fi.integrableOn (fun p => le_add_of_nonneg_right
      (nv p))).trans (setIntegral_mono_set fi.integrableOn (ae_of_all _ nn)
        (Filter.Eventually.of_forall sub))
  have sub : Icc l u ⊆ Icc a b := (Icc_subset_Icc (by linarith) (by linarith)).trans inc
  apply (holeArea_mono P sub).trans
  have eqv : holeArea P (Icc a b) = ∫ p in Prod.snd ⁻¹' Icc a b, v p := by
    unfold v
    rw [holeArea, setIntegral_indicator ms, setIntegral_const, smul_eq_mul, mul_one, inter_comm]
  exact eqv.trans_le (integral_mono iv.integrableOn fi.integrableOn fun p =>
    le_add_of_nonneg_left (nw p))

end SquarePacking.Deficiency.StripFlow
