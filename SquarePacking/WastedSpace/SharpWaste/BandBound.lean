module

public import SquarePacking.WastedSpace.SharpWaste.BandSwing
public import SquarePacking.WastedSpace.TiltCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The fourfold band down to inverse squared waste

The phase estimate charges the band on a good square, while all
discarded squares and all large local waste together cost O(E).
This last term is absorbed whenever Rs ≥ 1.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

private theorem band_volume {u R E A : ℝ} (hu : 0 < u) (ha : 0 < A) (he : 0 ≤ E)
    {S : Set Point} (ms : MeasurableSet S) (h : volume S ≤ ENNReal.ofReal (A * E / u ^ 2))
    (le : E ≤ R) :
    Integrable (S.indicator (fun _ => (1 : ℝ))) ∧
    u ^ 2 * (∫ z, S.indicator (fun _ => (1 : ℝ)) z) ≤ A * R := by
  have fin := h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(integrableOn_const fin.ne).integrable_indicator ms, ?_⟩
  rw [integral_indicator ms, setIntegral_const, smul_eq_mul, mul_one, measureReal_def, mul_comm]
  have sum := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by positivity)] at sum
  exact ((le_div_iff₀ (by positivity)).mp sum).trans (mul_le_mul_of_nonneg_left le ha.le)

private theorem band_area {u C A K S E : ℝ} (hu : 0 < u)
    (area : u ^ 2 * S ≤ A * E)
    (mass : K = (2 * (1000 / u)) ^ 2 * ((diskArea 10).toReal * E)) :
    16 * u ^ 2 * (S + C * K) ≤
      (16 * A + 64000000 * C * (diskArea 10).toReal) * E := by
  rw [mass, mul_add]
  have eq : 16 * u ^ 2 * (C * ((2 * (1000 / u)) ^ 2 * ((diskArea 10).toReal * E))) =
      64000000 * C * (diskArea 10).toReal * E := by field_simp; ring
  linarith only [area, eq]

theorem fourfold_band_estimate :
    ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧
      ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L → 0 < P.waste →
      ∀ {s R : ℝ}, 0 < s → s ≤ δ → P.waste ≤ R → 1 ≤ R * s →
        ∑ i, bandEnergy P (s ^ 2) i ≤ D * (R ^ 2 * s) := by
  obtain ⟨A, C, ha, hc, sep⟩ := packing_band_oscillation
  obtain ⟨B, δ, hb, hδ, osc⟩ := band_swing_bound
  let D := 16 * A + 64000000 * C * (diskArea 10).toReal
  have hd : 0 < D := by unfold D; positivity
  refine ⟨D + 2 * B, min δ (min 1 (Real.pi / 80)), by positivity, by positivity, ?_⟩
  intro n L P hl he s R hs hs' hE hR
  obtain ⟨hδs, lt⟩ := le_min_iff.mp hs'
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp lt
  let u := s ^ 2
  have hu := sq_pos_of_pos hs
  obtain ⟨S, ms, vol, obs⟩ := sep P hl hu (by nlinarith)
  obtain ⟨iS, size⟩ := band_volume hu ha he.le ms vol le_rfl
  let tile := P.pinwheelCompletion
  let K := fun z => boxWaste tile z (1000 / u)
  have hv := P.volume_pinwheelCompletion_uncovered hl
  obtain ⟨iK, mass⟩ := integral_boxWaste tile (hv.trans_ne ENNReal.ofReal_ne_top)
    (by positivity : 0 ≤ 1000 / s ^ 2)
  rw [hv, ENNReal.toReal_ofReal he.le] at mass
  let stage := fun d z => taper P u z * phaseSwing (character tile d) z (100 / u)
  obtain ⟨iH, hH⟩ := osc P hl he hs hδs hE hR .horizontal
  obtain ⟨iV, hV⟩ := osc P hl he hs hδs hE hR .vertical
  let F := S.indicator (fun _ => (1 : ℝ))
  have ix : Integrable (fun z => F z + C * K z) := iS.add (iK.const_mul C)
  have iy : Integrable (fun z => stage .horizontal z + stage .vertical z) := iH.add iV
  rw [← P.integral_weightDensity]
  apply (integral_mono (P.integrable_weightDensity _) ((ix.const_mul (16 * u ^ 2)).add
    (iy.const_mul (u ^ 2))) (fun z => band_density_le P hu hc S z (obs z))).trans
  simp only [Pi.add_apply]
  rw [integral_add (ix.const_mul _) (iy.const_mul _), integral_const_mul, integral_const_mul,
    integral_add iS (iK.const_mul _), integral_add iH iV, integral_const_mul]
  have r : P.waste ≤ R ^ 2 * s := hE.trans
    (by nlinarith [mul_le_mul_of_nonneg_left hR (he.trans_le hE).le])
  rw [add_mul, mul_add (u ^ 2)]
  exact add_le_add ((band_area (C := C) hu size mass).trans (mul_le_mul_of_nonneg_left r hd.le))
    ((add_le_add hH hV).trans_eq (by ring))

end SquarePacking.WastedSpace.SharpWaste
