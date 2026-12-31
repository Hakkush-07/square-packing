module

public import SquarePacking.SquareCovering.Rigidity.Current.Carrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From a smoothed transport equation to the single-band estimate -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

open Current

variable {n m : ℕ} {t : Fin n → UnitSquare} {L : ℝ} {f : Point → ℝ}

/-- Conditions on the two smoothed fields used in the section argument.
See `transport_estimate` in `TransportBound` for their construction. -/
def TransportEstimate (K : ℝ) : Prop :=
  ∀ {n : ℕ} {t : Fin n → UnitSquare} {L : ℝ}, 1 ≤ L → Covers t (rect L L) →
    ∀ {m : ℕ}, 4 ≤ (m : ℝ) → ∀ d : TransportDirection,
      let E := (n : ℝ) - L ^ 2
      let J := Ioo (m : ℝ) (L - m)
      ∃ (V : Point → ℂ) (G H : Point → ℝ), Flow L m V G H ∧
        (∀ z ∈ J ×ˢ J, V z = average t L m d (d.physical z)) ∧
        (∫ p, cost V G H p) ≤ K * (E * √(m : ℝ) + E ^ 2 / m)

private theorem section_bound (h : Control t L f) (hl : 0 ≤ L) (c : Covers t (rect L L))
    (d : TransportDirection) (hm : 4 ≤ (m : ℝ)) {V : Point → ℂ} {G H : Point → ℝ}
    (flow : Flow L m V G H)
    (same : ∀ z ∈ Ioo (m : ℝ) (L - m) ×ˢ Ioo (m : ℝ) (L - m),
      V z = average t L m d (d.physical z)) {y : ℝ} (hy : y ∈ Ioo (m : ℝ) (L - m)) :
    (∫ x in Ioo (m : ℝ) (L - m), loss t L m (phase d) (d.physical (x, y))) ≤
      4 * (m : ℝ) + (∫ p, cost V G H p) + 18 * √(m : ℝ) * ∫ p, f p := by
  have mp : 0 < (m : ℝ) := by linarith only [hm]
  obtain ⟨b, bi, nn, eq, bd⟩ := averaged_projection h hl c d mp y
  let I := Ioo (m : ℝ) (L - m)
  have bound : ∀ q, ‖phase d q‖ = 1 := fun q => norm_gridPhase _
  have ii : IntegrableOn (fun x => 1 - power V (x, y)) I :=
    (continuous_const.sub ((flow.smooth.continuous.comp
      (continuous_id.prodMk continuous_const)).norm.pow 2)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
  have li : IntegrableOn (fun x => loss t L m (phase d) (d.physical (x, y))) I := by
    apply IntegrableOn.of_bound measure_Ioo_lt_top ((loss_measurable ..).comp
      (d.physical.continuous.comp (continuous_id.prodMk continuous_const)).measurable
        ).aestronglyMeasurable 1
    exact ae_of_all _ fun x => by
      have e := loss_range c mp bound (d.physical (x, y))
      change ‖loss t L m (phase d) (d.physical (x, y))‖ ≤ 1
      rw [Real.norm_of_nonneg e.1]
      exact e.2
  have ri := bi.const_mul (18 * √(m : ℝ))
  have comp : (∫ x in I, loss t L m (phase d) (d.physical (x, y))) ≤
      ∫ x in I, (1 - power V (x, y)) + 18 * √(m : ℝ) * b x := by
    apply integral_mono_ae li (ii.add ri.integrableOn)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae bd] with x hx hb
    let z := d.physical (x, y)
    have e : ‖V (x, y) - phaseAverage t L (kernel m z) (phase d)‖ ≤ 18 * √(m : ℝ) * b x := by
      rw [same _ ⟨hx, hy⟩]
      exact (average_error d hm z).trans (mul_le_mul_of_nonneg_left hb (by positivity))
    have small : power V (x, y) ≤ ‖V (x, y)‖ := by
      rw [power, sq]
      exact mul_le_of_le_one_right (norm_nonneg _) (flow.bounded _)
    change 1 - ‖phaseAverage t L (kernel m z) (phase d)‖ ≤
      1 - power V (x, y) + 18 * √(m : ℝ) * b x
    linarith only [small, (norm_sub_norm_le _ _).trans e]
  rw [integral_add ii ri.integrableOn, integral_const_mul] at comp
  exact comp.trans (add_le_add (flow.section_loss mp hy)
    (mul_le_mul_of_nonneg_left ((setIntegral_le_integral bi (ae_of_all _ nn)).trans_eq eq)
      (by positivity)))

/-- The transverse projections compare the masked current to the
unmasked test at a cost of order `E √m`, including both orientations. -/
theorem TransportEstimate.sections {K : ℝ} (est : TransportEstimate K) (hk : 0 < K) :
    ∃ C > (0 : ℝ), SectionEstimate C := by
  obtain ⟨P, hp, existsF⟩ := exists_control
  refine ⟨4 + K + 18 * P, by positivity, ?_⟩
  intro n t L A hl c ha he m hm
  have l := zero_le_one.trans hl
  have a := zero_lt_one.trans_le ha
  have mp : 0 < (m : ℝ) := by linarith only [hm]
  have e : 0 ≤ (n : ℝ) - L ^ 2 := by simpa [sq] using c.area_le_card l l
  obtain ⟨f, h, bill⟩ := existsF l c
  let J := Ioo (m : ℝ) (L - m)
  have each (d : TransportDirection) (y : ℝ) (hy : y ∈ J) :
      (∫ x in J, loss t L m (phase d) (d.physical (x, y))) ≤
        (4 + K + 18 * P) * (m + A * √(m : ℝ) + A ^ 2 / m) := by
    obtain ⟨V, G, H, flow, same, pay⟩ := est hl c hm d
    have top : (∫ p, cost V G H p) ≤ K * (A * √(m : ℝ) + A ^ 2 / m) :=
      pay.trans (by gcongr)
    have bd := bill.trans (mul_le_mul_of_nonneg_left he hp.le)
    apply (section_bound h l c d hm flow same hy).trans
    have c₁ := mul_le_mul_of_nonneg_left bd (by positivity : 0 ≤ 18 * √(m : ℝ))
    linarith only [top, c₁, (by positivity :
      0 ≤ 4 * (A * √(m : ℝ) + A ^ 2 / m) + K * m + 18 * P * (m + A ^ 2 / m))]
  have X : phase .horizontal = horizontal := by
    funext q
    simp only [horizontal, Fourier.mode, one_mul]
    rfl
  have Y : phase .vertical = vertical := by
    funext q
    simp only [vertical, Fourier.mode, one_mul]
    rfl
  rw [← X, ← Y]
  exact ⟨ae_of_all _ (each .horizontal), ae_of_all _ (each .vertical)⟩

theorem TransportEstimate.bands {K : ℝ} (est : TransportEstimate K) (hk : 0 < K) :
    ∃ B > (0 : ℝ), ∃ u₀ > (0 : ℝ), BandEstimate B u₀ := by
  obtain ⟨C, hc, sections⟩ := est.sections hk
  exact sections.bands hc

end Rigidity

end SquarePacking.SquareCovering
