module

public import SquarePacking.SquareCovering.Sharp.RegionCost
public import SquarePacking.WastedSpace.SharpWaste.Spans.UniformTravel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common integrable derivative bound and the quadratic cost of straightening -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s a b l r C W u y σ : ℝ}
    {d : TransportDirection} {F : TransverseFlow (d.sectionVelocity (speed t L δ)) s}

open Rigidity.Current

def tiltNorm (t : Fin n → UnitSquare) (L δ : ℝ) (d : TransportDirection) (p : Point) :=
  ‖vector t L δ (d.physical p)‖

theorem tilt_cont (t : Fin n → UnitSquare) (L : ℝ) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (d : TransportDirection) : Continuous (tiltNorm t L δ d) :=
  (vector_continuous t L hp hs).norm.comp d.physical.continuous

theorem cover_lines :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L δ : ℝ},
    Covers t (rect L L) → 0 ≤ L → 0 < δ → δ ≤ Real.pi / 8 → ∀ d : TransportDirection,
    let g := tiltNorm t L δ d
    ∃ w : Point → ℝ≥0∞, Measurable w ∧
      (∫⁻ p, w p) ≤ ENNReal.ofReal (C * (n - L ^ 2 : ℝ)) ∧
      Controlled g w ∧ Controlled (g ∘ Prod.swap) (w ∘ Prod.swap) := by
  obtain ⟨K, hk, ctrl⟩ := mass_control
  have nn := variation_nonneg
  let B := 9 * kernelVariation * K
  have nb : 0 ≤ B := by unfold B; positivity
  refine ⟨2 * B * (diskArea 12).toReal + 1, by positivity, ?_⟩
  intro n t L δ c hl hp hs d g
  let b := fun p => B * density t L 12 p
  have mb : Measurable b := measurable_const.mul (continuous_density ..).measurable
  have k (j : TransportDirection) : Controlled (tiltNorm t L δ j) (fun p =>
      ENNReal.ofReal (b (j.physical p)) + ENNReal.ofReal (b (j.physical p))) := by
    intro x y u
    have r := component_controlled j
      ((average_regular t L (abs_signedCap_le hp.le)).of_le (by simp))
      (b := b) (fun p => (gradients c hl (ctrl hl c) hp hs p).1.trans_eq
        (by unfold b B density; ring)) x y u
    have i := component_controlled j
      ((average_regular t L (cross_bound hp hs)).of_le (by simp))
      (b := b) (fun p => (gradients c hl (ctrl hl c) hp hs p).2.1.trans_eq
        (by unfold b B density; ring)) x y u
    have h := (abs_norm_sub_norm_le (vector t L δ (j.physical (y, u)))
      (vector t L δ (j.physical (x, u)))).trans (Complex.norm_le_abs_re_add_abs_im _)
    have m : Measurable (fun z => ENNReal.ofReal (b (j.physical (z, u)))) :=
      (mb.comp (j.physical.continuous.measurable.comp
        (measurable_id'.prodMk measurable_const))).ennreal_ofReal
    rw [lintegral_add_left m]
    exact (ENNReal.ofReal_le_ofReal h).trans
      ((ENNReal.ofReal_add_le ..).trans (add_le_add r i))
  have m : Measurable (fun p => ENNReal.ofReal (b (d.physical p))) :=
    (mb.comp d.physical.continuous.measurable).ennreal_ofReal
  refine ⟨_, m.add m, ?_, k d, ?_⟩
  · obtain ⟨ii, mass⟩ := density_integral c hl 12
    have j : Integrable (fun p => B * density t L 12 (d.physical p)) :=
      ((physical_preserves d).integrable_comp_of_integrable ii).const_mul B
    have ne : 0 ≤ (n : ℝ) - L ^ 2 := sub_nonneg.mpr (by simpa [sq] using c.area_le_card hl hl)
    change (∫⁻ p, (ENNReal.ofReal (b (d.physical p)) + ENNReal.ofReal (b (d.physical p)))) ≤ _
    rw [lintegral_add_left m]
    unfold b
    rw [← ofReal_integral_eq_lintegral_ofReal j (ae_of_all _ fun _ =>
      mul_nonneg nb ENNReal.toReal_nonneg), integral_const_mul, integral_physical, mass,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [ne])
  cases d
  · exact k .horizontal
  exact k .vertical

theorem straighten :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L δ : ℝ},
    Covers t (rect L L) → 0 ≤ L → n = number ⊤ L → 0 < δ → δ ≤ 1 / 4 →
    ∀ {s r : ℝ} {d : TransportDirection}
      (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s), s ≤ -1 → s ≤ r →
    let g := tiltNorm t L δ d
    ∃ a : ℝ → ℝ≥0∞, Measurable a ∧
      (∫⁻ y, a y) ≤ ENNReal.ofReal (C * (n - L ^ 2 : ℝ) ^ 2) ∧
      ∀ y, (∫⁻ u in Icc s r, ENNReal.ofReal |g (F.position u y, u) - g (y, u)|) ≤ a y := by
  obtain ⟨A, pa, lines⟩ := cover_lines
  obtain ⟨B, pb, tr⟩ := transport
  refine ⟨2 * B * A, by positivity, ?_⟩
  intro n t L δ c hl opt hp hd s r d F start sr g
  have hs : δ ≤ Real.pi / 8 := by linarith [Real.pi_gt_three]
  obtain ⟨w, mw, bound, along, _⟩ := lines c hl hp hs d
  obtain ⟨cv, _, get⟩ := tr c hl opt hp hd (le_refl 0) (by positivity) d start sr
  obtain ⟨D, data, mass⟩ := get F
  let R := B * (n - L ^ 2 : ℝ)
  have nr : 0 ≤ R := mul_nonneg pb.le (sub_nonneg.mpr (by simpa [sq] using c.area_le_card hl hl))
  have m := line_measurable mw R
  refine ⟨fun y => ∫⁻ u, lineError w R y u, m.lintegral_prod_right, ?_, ?_⟩
  · rw [lintegral_lintegral_swap (f := lineError w R) m.aemeasurable]
    have eq := line_total mw nr 0
    simp only [add_zero] at eq
    rw [eq]
    apply (mul_le_mul_right bound _).trans_eq
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold R
    ring
  intro y
  refine le_trans ?_ (setLIntegral_le_lintegral (Icc s r) (lineError w R y))
  exact setLIntegral_mono' measurableSet_Icc fun u hu => (along y _ u).trans
    (in_line ((data.shift hp hs cv hu y).trans mass))

end SquarePacking.SquareCovering.Sharp
