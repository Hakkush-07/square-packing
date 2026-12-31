module

public import SquarePacking.SquareCovering.Sharp.ColumnEnergy
public import SquarePacking.WastedSpace.SharpWaste.Spans.SignShift
public import SquarePacking.WastedSpace.SharpWaste.Spans.FlatSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two sign masks and a common energy sample in physical units -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

open scoped Interval

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s r W a T η A ε σ μ B D X : ℝ}
    {F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s}
    {I : Finset ℤ} {Q : ↥I → WindowProfile}

/-- Use the packing library's line estimates at scale one. All cutoffs and
energies in this section are in the original coordinates of the cover. -/
abbrev ChosenColumn (f w : ℝ → ℝ) (S : Set ℝ) (L J Δ T η A ε σ : ℝ) :=
  SampleLine f (fun u => |f u|) w S 1 (1 - Δ) (2 * A - ε) T η ε σ L J

def heightLoss (J T η Z : ℝ) := 8 * J * T / η + Z + 2 * (J + 2)

theorem sample_column {f w : ℝ → ℝ} {J Δ Z : ℝ}
    (rate : RegularLine f w T L) (pt : 0 < T) (ph : 0 < η) (ps : 0 < σ)
    (pe : 0 < ε) (nj : 0 ≤ J) (nz : 0 ≤ Z)
    (energy : ENNReal.ofReal (2 * Δ - σ) ≤ traceEnergy f)
    (low : smallMoment (fun u => |f u|) η ≤ ENNReal.ofReal σ)
    (high : (∫⁻ u in Icc (-2) (L + 2), ENNReal.ofReal (|f u| - A)) ≤
      ENNReal.ofReal (excessTolerance σ ε T))
    {V : Set ℝ} (mv : MeasurableSet V) (size : volume V ≤ ENNReal.ofReal Z)
    (small : T ^ 2 * heightLoss J T η Z ≤ σ) :
    ∃ S : Set ℝ, Disjoint S V ∧ ChosenColumn f w S L J Δ T η A ε σ := by
  have line : LineData f (fun u => |f u|) w 1 (1 - Δ) (2 * A - ε)
      T η ε σ (excessTolerance σ ε T) L := by
    refine ⟨by simpa using rate, rate.cont.abs, fun _ => le_rfl, by simpa using low, ?_, ?_⟩
    · rwa [show 2 * (1 - (1 - Δ)) - σ = 2 * Δ - σ by ring]
    simpa only [one_pow, div_one, mul_one, show (2 * A - ε) / 2 + ε / 2 = A by ring] using high
  obtain ⟨Y, my, cy, stable⟩ := rate.stable ph nj
  let M := Icc (-2) J ∪ Icc (L - J) (L + 2)
  let U := (Y ∪ V) ∪ M
  have mu : MeasurableSet U :=
    (my.union mv).union (measurableSet_Icc.union measurableSet_Icc)
  have ends : volume M ≤ ENNReal.ofReal (2 * (J + 2)) := by
    apply (measure_union_le ..).trans
    rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have vol : volume U ≤ ENNReal.ofReal (heightLoss J T η Z) := by
    apply (measure_union_le ..).trans
    apply (add_le_add ((measure_union_le ..).trans (add_le_add cy size)) ends).trans_eq
    rw [← ENNReal.ofReal_add (by positivity) nz, ← ENNReal.ofReal_add (by positivity)
      (by positivity)]
    rfl
  have cost : ENNReal.ofReal ((T / (1 : ℝ) ^ 12) ^ 2) * volume U ≤ ENNReal.ofReal σ := by
    rw [one_pow, div_one]
    exact (mul_le_mul_right vol _).trans
      ((ENNReal.ofReal_mul (by positivity : 0 ≤ T ^ 2)).symm.le.trans
      (ENNReal.ofReal_le_ofReal small))
  have masks := line.masks one_pos ph ps
  refine ⟨band _ _ _ _ _ _ U L, ?_, line.rate, masks, band_measurable line mu, ?_, ?_, ?_, ?_,
    band_energy line one_pos pt ps pe mu cost⟩
  · exact disjoint_left.mpr fun _ ht h => ht.1.2 (.inl (.inr h))
  · apply le_trans (measure_mono ?_) masks.size
    exact fun _ ht => (half_le_self (by positivity : 0 ≤ η / (1 : ℝ) ^ 12)).trans ht.2.1
  · intro y hy
    exact ⟨le_of_not_ge fun l => hy.1.2 (.inr (.inl ⟨hy.1.1.1, l⟩)),
      le_of_not_ge fun l => hy.1.2 (.inr (.inr ⟨l, hy.1.1.2⟩))⟩
  · exact fun _ ht => ⟨ht.2.1, le_rfl, ht.2.2⟩
  · intro y hy z near
    simpa only [one_pow, div_one] using stable y (fun h => hy.1.2 (.inl (.inl h))) z near

theorem ChosenColumn.retained {f w : ℝ → ℝ} {J Δ h : ℝ} {S : Set ℝ}
    (line : ChosenColumn f w S L J Δ T η A ε σ) (ph : 0 < η) (small : |h| ≤ J) :
    ENNReal.ofReal (2 * Δ - 4 * σ) ≤ (∫⁻ y in S, ENNReal.ofReal (f y ^ 2)) ∧
    (∀ y ∈ S, |f y| ∈ Icc η (A + ε / 2)) ∧
    InjOn (signShift f h) S ∧ InjOn (signShift f (-h)) S := by
  refine ⟨?_, ?_, line.inj one_pos ph small, line.inj one_pos ph (by rwa [abs_neg])⟩
  · rw [show 2 * Δ - 4 * σ = 2 * (1 - (1 - Δ)) - 4 * σ by ring]
    exact line.energy
  intro y hy
  have := line.angles y hy
  simp only [one_pow, div_one] at this
  exact ⟨this.1, by linarith [this.2.2]⟩

end SquarePacking.SquareCovering.Sharp
