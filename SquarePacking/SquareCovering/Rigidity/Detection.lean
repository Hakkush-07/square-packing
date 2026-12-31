module

public import SquarePacking.SquareCovering.Rigidity.Projection
public import SquarePacking.SquareCovering.Rigidity.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting a band from two directional tests on its interior -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

open Control

variable {n : ℕ} {t : Fin n → UnitSquare} {L u H : ℝ} {f F G : Point → ℝ}

/-- Two nonnegative tests, supported on the band, detect the good
interior windows. Each needs a bound in only one direction. The two
remaining terms account for the boundary and the discarded windows. -/
theorem band_of_tests (h : Control t L f) (hl : 0 ≤ L) (c : Covers t (rect L L))
    (hu : 0 < u) (m : ℕ) (hH : 0 ≤ H)
    (fi : Integrable F) (fnn : ∀ p, 0 ≤ F p) (fs : ∀ p, p ∉ band t L u → F p = 0)
    (gi : Integrable G) (gnn : ∀ p, 0 ≤ G p) (gs : ∀ p, p ∉ band t L u → G p = 0)
    (cols : ∀ᵐ x : ℝ, col F x ≤ H) (rows : ∀ᵐ y : ℝ, row G y ≤ H)
    (detect : ∀ᵐ p : Point, p ∈ interiorBand t L u m → WindowBounds t L p m → 1 ≤ F p + G p) :
    u ^ 2 * volume.real (band t L u) ≤
      (4 * (u * H) + 8 * (u * m)) * (∫ p, f p) +
      (2 * (u * m)) ^ 2 * (3 * (∫ p, f p) + (n - L ^ 2)) := by
  obtain ⟨r, ri, rnn, cost, good⟩ := regular_windows h hl c m
  let S := interiorBand t L u m
  have ms : MeasurableSet S := measurable_interiorBand t L u m
  have cmp : (S.indicator (1 : Point → ℝ)) ≤ᵐ[volume] (F + G + r) := by
    filter_upwards [detect, good] with p hit hp
    have nn := add_nonneg (fnn p) (gnn p)
    simp only [Pi.add_apply]
    by_cases e : p ∈ S
    · rw [indicator_of_mem e, Pi.one_apply]
      rcases lt_or_ge (r p) 1 with small | big
      · exact (hit e (hp small)).trans (le_add_of_nonneg_right (rnn _))
      · exact big.trans (le_add_of_nonneg_left nn)
    · rw [indicator_of_notMem e]
      exact add_nonneg nn (rnn _)
  have area := integral_mono_of_nonneg
    (ae_of_all _ fun p => indicator_nonneg (fun _ _ => zero_le_one) p) ((fi.add gi).add ri) cmp
  rw [integral_indicator ms, setIntegral_const, smul_eq_mul, mul_one] at area
  have sum : (∫ p, (F + G + r) p) = (∫ p, F p) + (∫ p, G p) + ∫ p, r p := by
    exact (integral_add (fi.add gi) ri).trans
      (congrArg (· + ∫ p, r p) (integral_add fi gi))
  rw [sum, cost] at area
  unfold S at area
  have colCost := by_columns h hl c hu hH fi fs cols
  have rowCost := by_rows h hl c hu hH gi gs rows
  linarith only [collar h hl c hu (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_left area (sq_nonneg u),
    mul_le_mul_of_nonneg_left colCost hu.le, mul_le_mul_of_nonneg_left rowCost hu.le]

/-- At radius comparable to `1/u` the required section budget is of
order `1/u + A/√u + A²u`. This implication leaves the construction
and estimates of the two tests as an explicit hypothesis. -/
theorem band_estimate_of_tests {D u₀ : ℝ} (hd : 0 < D)
    (tests : ∀ {n : ℕ} {t : Fin n → UnitSquare} {L A u : ℝ},
      1 ≤ L → Covers t (rect L L) → 1 ≤ A → (n : ℝ) - L ^ 2 ≤ A → 0 < u → u ≤ u₀ →
      ∃ (m : ℕ) (H : ℝ) (F G : Point → ℝ),
        u * m ≤ D ∧ 0 ≤ H ∧ u * H ≤ D * (1 + A * √u + A ^ 2 * u ^ 2) ∧
        Integrable F ∧ (∀ p, 0 ≤ F p) ∧ (∀ p, p ∉ band t L u → F p = 0) ∧
        Integrable G ∧ (∀ p, 0 ≤ G p) ∧ (∀ p, p ∉ band t L u → G p = 0) ∧
        (∀ᵐ x : ℝ, col F x ≤ H) ∧ (∀ᵐ y : ℝ, row G y ≤ H) ∧
        ∀ᵐ p : Point, p ∈ interiorBand t L u m → WindowBounds t L p m → 1 ≤ F p + G p) :
    ∃ K > (0 : ℝ), BandEstimate K u₀ := by
  obtain ⟨C, hc, supply⟩ := exists_control
  refine ⟨12 * D * C + (2 * D) ^ 2 * (3 * C + 1), by positivity, ?_⟩
  intro n t L A u hl c ha he hu scale
  obtain ⟨m, H, F, G, radius, hH, size, fi, fnn, fs, gi, gnn, gs, cols, rows, det⟩ :=
    tests hl c ha he hu scale
  have l := zero_le_one.trans hl
  have a := zero_lt_one.trans_le ha
  obtain ⟨f, h, cost⟩ := supply l c
  have pay := cost.trans (mul_le_mul_of_nonneg_left he hc.le)
  have pos : 0 ≤ ∫ p, f p := integral_nonneg h.nonneg
  have nonneg : 0 ≤ (n : ℝ) - L ^ 2 := by simpa [sq] using c.area_le_card l l
  let W := 1 + A * √u + A ^ 2 * u ^ 2
  have one : 1 ≤ W := by
    unfold W
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have r : u * m ≤ D * W := radius.trans (le_mul_of_one_le_right hd.le one)
  have first : 4 * (u * H) + 8 * (u * m) ≤ 12 * D * W := by
    change u * H ≤ D * W at size
    linarith only [size, r]
  have more := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right a.le one)
    (by positivity : 0 ≤ 3 * C + 1)
  have second : 3 * (∫ p, f p) + (n - L ^ 2) ≤ (3 * C + 1) * (A * W) :=
    le_trans (by linarith only [he, pay]) more
  apply (band_of_tests h l c hu m hH fi fnn fs gi gnn gs cols rows det).trans
  have v := zero_lt_one.trans_le one
  have localCost := mul_le_mul first pay pos (by positivity)
  have windowCost := mul_le_mul
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left radius
      (by norm_num : (0 : ℝ) ≤ 2)) 2) second (by positivity) (sq_nonneg _)
  apply (add_le_add localCost windowCost).trans_eq
  unfold W
  ring

end Rigidity

end SquarePacking.SquareCovering
