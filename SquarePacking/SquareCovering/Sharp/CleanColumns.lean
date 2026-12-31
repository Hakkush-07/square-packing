module

public import SquarePacking.SquareCovering.Sharp.Comparison
public import SquarePacking.SquareCovering.Sharp.ColumnRatio
import Mathlib.Tactic.Ring

/-! # Removing multiple coverage at a point and both translates -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s r H R S B : ℝ}
  {d : TransportDirection} {v : Point → ℝ} {F : TransverseFlow v s} {D : ℝ → ℝ}

def physicalPhase (t : Fin n → UnitSquare) (L : ℝ) (d : TransportDirection) :=
  fullPhase d (complete t L) ∘ d.physical.symm

theorem trace_exception (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (d : TransportDirection) :
    ∀ᵐ y : ℝ, ∀ᵐ x : ℝ, excessDensity t L (x, y) < 1 →
      physicalPhase t L d (x, y) = character t L d (x, y) := by
  have h := (Rigidity.Current.physical_preserves .horizontal).quasiMeasurePreserving.ae
    (unit_or_multiple c hl opt d)
  rw [Measure.volume_eq_prod] at h
  filter_upwards [Measure.ae_ae_of_ae_prod h] with y hy
  filter_upwards [hy] with x hx
  exact fun small => hx.resolve_left small.not_ge

theorem clean_columns (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (d : TransportDirection) (u H : ℝ) :
    ∃ U : Set ℝ, MeasurableSet U ∧
      volume U * ENNReal.ofReal H ≤ ENNReal.ofReal (3 * (n - L ^ 2 : ℝ)) ∧
      ∀ x ∉ U, ∃ V : Set ℝ, MeasurableSet V ∧ volume V ≤ ENNReal.ofReal H ∧
        ∀ y ∉ V, physicalPhase t L d (x, y) = character t L d (x, y) ∧
          ∀ h ∈ ({u, -u} : Set ℝ),
            physicalPhase t L d ((x, y) + (0, h)) = character t L d ((x, y) + (0, h)) := by
  let Z := {p | physicalPhase t L d p = character t L d p}ᶜ
  have mz : MeasurableSet Z := (measurableSet_eq_fun
    ((measurable_fullPhase ..).comp d.physical.symm.continuous.measurable)
    (measurable_character t L d)).compl
  have sz : volume Z ≤ ENNReal.ofReal (n - L ^ 2 : ℝ) := by
    have h : Z ≤ᵐ[volume] {p | 1 ≤ excessDensity t L p} := by
      filter_upwards [unit_or_multiple c hl opt d] with p hp
      exact fun bad => hp.resolve_right bad
    obtain ⟨ii, eq, _⟩ := c.integral_density hl
    apply (measure_mono_ae h).trans
    simpa only [eq, div_one] using tail_volume ii c.density_nonneg zero_lt_one
  let T (a : ℝ) := (fun p : Point => p + (0, a)) ⁻¹' Z
  have mt (a) : MeasurableSet (T a) := mz.preimage (measurable_id'.add_const _)
  let : (volume : Measure Point).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have st (a) : volume (T a) = volume Z :=
    (measurePreserving_add_right volume ((0, a) : Point)).measure_preimage mz.nullMeasurableSet
  have m := mz.union ((mt u).union (mt (-u)))
  obtain ⟨U, mu, size, good⟩ := discard_tall_sections m H
  refine ⟨U, mu, size.trans ((measure_union_le ..).trans
    ((add_le_add sz ((measure_union_le ..).trans (add_le_add ((st u).trans_le sz)
      ((st (-u)).trans_le sz)))).trans ?_)), fun x hx => ⟨_, m.preimage measurable_prodMk_left,
      good x hx, ?_⟩⟩
  · have ne : 0 ≤ (n - L ^ 2 : ℝ) := sub_nonneg.mpr (by simpa [sq] using c.area_le_card hl hl)
    rw [← ENNReal.ofReal_add ne ne, ← ENNReal.ofReal_add ne (add_nonneg ne ne)]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  intro y hy
  refine ⟨Classical.byContradiction fun bad => hy (Or.inl bad), ?_⟩
  intro a ha
  rcases mem_insert_iff.mp ha with rfl | e
  · exact Classical.byContradiction fun bad => hy (Or.inr (Or.inl bad))
  rw [mem_singleton_iff.mp e]
  exact Classical.byContradiction fun bad => hy (Or.inr (Or.inr bad))

end SquarePacking.SquareCovering.Sharp
