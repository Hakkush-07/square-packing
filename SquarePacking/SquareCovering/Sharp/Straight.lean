module

public import SquarePacking.SquareCovering.Sharp.Sections
public import SquarePacking.SquareCovering.Sharp.SectionScale
import Mathlib.Tactic.Linarith

/-! # Sharp energy on almost every straight section -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Sharp

/-- The cost includes a nonnegative pointwise error in the measured angles.
Any fixed multiple of the profile still gives the leading quadratic energy
on most rows and columns, including in the middle range. -/
theorem straight_energy {C ε : ℝ} (hc : 1 ≤ C) (pe : 0 < ε) :
    ∃ T ≥ (1 : ℝ), ∀ {L : ℝ}, 1 ≤ L → T ≤ (⌈L⌉₊ - L) * L ^ (5 / 8 : ℝ) →
      ∀ {n : ℕ} {t : Fin n → UnitSquare}, Covers t (rect L L) →
        ∀ {w : Point → ℝ}, (∀ p, 0 ≤ w p) → Integrable w →
          (n : ℝ) - L ^ 2 + (∫ p, w p) ≤ C * profile L → Straight t L ε w := by
  obtain ⟨K, hk, bound⟩ := straight_criterion
  let q := min 1 (ε / 100)
  have hq : 0 < q := by unfold q; positivity
  have eps : 100 * q ≤ ε := by linarith only [show q ≤ ε / 100 from min_le_right ..]
  obtain ⟨T, ht, scale⟩ := section_scale hq (one_le_mul_of_one_le_of_one_le hk hc)
  refine ⟨T, ht, fun {L} hl far {n t} c {w} hw iw pay => ?_⟩
  have one : (⌈L⌉₊ : ℝ) - L ≤ 1 := by
    linarith only [Nat.ceil_lt_add_one (zero_le_one.trans hl)]
  obtain ⟨A, le, large, lin, cub⟩ :=
    scale hl (sub_nonneg.mpr (Nat.le_ceil _)) one far
  apply bound hl rfl hq (min_le_left ..) eps large lin cub c hw iw
  rw [mul_assoc] at le
  have z : 0 ≤ ∫ p, w p := integral_nonneg hw
  apply le_trans _ ((mul_le_mul_of_nonneg_left pay (zero_le_one.trans hk)).trans le)
  linarith only [mul_le_mul_of_nonneg_right hk z]

end Sharp

/-- For optimal unrestricted covers, along every family with Δ L^(5/8) → ∞,
outside a common exceptional set of length at most ε L the squared tilt
integrates to at least (2 - ε) Δ in both directions. The same set works
for all measurable choices of incident tiles, even at multiply covered points. -/
theorem optimal_straight_energy {α : Type*} {l : Filter α} {L : α → ℝ}
    (hl : Tendsto L l atTop)
    (apart : Tendsto (fun i => (⌈L i⌉₊ - L i) * L i ^ (5 / 8 : ℝ)) l atTop)
    {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ i in l, ∀ t : Fin (number ⊤ (L i)) → UnitSquare,
      Covers t (rect (L i) (L i)) → Sharp.Straight t (L i) ε := by
  obtain ⟨T, _, bound⟩ := Sharp.straight_energy (C := 3000000000000) (by norm_num) pe
  filter_upwards [hl.eventually (eventually_ge_atTop (10 ^ 80)),
    apart.eventually (eventually_ge_atTop T)] with i large far
  intro t c
  apply bound (by linarith only [large] : 1 ≤ L i) far c (fun _ => le_rfl) (integrable_zero ..)
  simpa [excess] using profile_upper large

end SquarePacking.SquareCovering
