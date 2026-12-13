module

public import SquarePacking.CubePacking.SquareSections.AreaTest
public import SquarePacking.CubePacking.SquareSections.Weights
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The integrated positive part for the reflected area weights -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.CubePacking.SquareSections

def ramp (j : Plane) (p : ℝ × ℝ) (v : ℝ) : ℝ := max (height j - p.1 - p.2 * v) 0

private theorem ramp_integrable (j : Plane) (p : ℝ × ℝ) :
    IntegrableOn (ramp j p) (Icc 0 1) volume := by
  have hc : Continuous (ramp j p) := by unfold ramp; fun_prop
  exact hc.continuousOn.integrableOn_compact isCompact_Icc

def moment (j : Plane) (p : ℝ × ℝ) : ℝ := ∫ v in Icc (0 : ℝ) 1, ramp j p v

private theorem moment_convex (j : Plane) : ConvexOn ℝ univ (moment j) := by
  refine ⟨convex_univ, ?_⟩
  intro p _ q _ t s ht hs sum
  have chord (v : ℝ) : ramp j (t • p + s • q) v ≤ t * ramp j p v + s * ramp j q v := by
    unfold ramp
    change max (height j - (t * p.1 + s * q.1) - (t * p.2 + s * q.2) * v) 0 ≤ _
    apply max_le
    · have hp := mul_le_mul_of_nonneg_left (le_max_left (height j - p.1 - p.2 * v) 0) ht
      have hq := mul_le_mul_of_nonneg_left (le_max_left (height j - q.1 - q.2 * v) 0) hs
      linarith [show t * height j + s * height j = height j by
        rw [← add_mul, sum, one_mul]]
    · exact add_nonneg (mul_nonneg ht (le_max_right ..)) (mul_nonneg hs (le_max_right ..))
  have left := (ramp_integrable j p).const_mul t
  have right := (ramp_integrable j q).const_mul s
  have bound := setIntegral_mono_on (ramp_integrable j (t • p + s • q)) (left.add right)
    measurableSet_Icc (fun v _ => chord v)
  simpa only [moment, smul_eq_mul, Pi.add_apply, integral_add left right,
    integral_const_mul] using bound

/-- The function D in the paper includes the factor two and the actual area weights. -/
def integratedArea (p : ℝ × ℝ) : ℝ :=
  ∑ j, (2 * (area j : ℝ) / 100000) * moment j p

theorem integratedArea_convex : ConvexOn ℝ univ integratedArea := by
  refine ⟨convex_univ, ?_⟩
  intro p _ q _ t s ht hs sum
  let w := fun j => 2 * (area j : ℝ) / 100000
  calc
    _ ≤ ∑ j, w j * (t * moment j p + s * moment j q) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left ((moment_convex j).2 trivial trivial ht hs sum)
        (by positivity)
    _ = _ := by
      change _ = t * integratedArea p + s * integratedArea q
      simp only [integratedArea, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [w]
      ring

theorem integratedArea_antitone (c : ℝ) : Antitone fun x => integratedArea (x, c) := by
  intro x y hxy
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply setIntegral_mono_on (ramp_integrable ..) (ramp_integrable ..) measurableSet_Icc
  intro v _
  exact max_le_max (by dsimp; linarith) le_rfl

/-- For the table used by both checkers, only the eight unrounded corner values
are needed to certify the analytic area test on the entire box. -/
theorem integratedArea_corner_test (p : SupportTerms) {b₀ b₁ c₀ c₁ h₀ h₁ : ℝ}
    (disk : ∀ b ∈ Icc b₀ b₁, ∀ c ∈ Icc c₀ c₁, b ^ 2 + c ^ 2 ≤ 1)
    (corners : ∀ b ∈ ({b₀, b₁} : Set ℝ), ∀ c ∈ ({c₀, c₁} : Set ℝ),
      ∀ h ∈ ({h₀, h₁} : Set ℝ), 0 ≤ areaTest p integratedArea b c h)
    {b c h : ℝ} (hb : b ∈ Icc b₀ b₁) (hc : c ∈ Icc c₀ c₁) (hh : h ∈ Icc h₀ h₁) :
    0 ≤ areaTest p integratedArea b c h :=
  areaTest_nonneg_of_corners integratedArea_convex integratedArea_antitone p disk corners hb hc hh

end SquarePacking.CubePacking.SquareSections
