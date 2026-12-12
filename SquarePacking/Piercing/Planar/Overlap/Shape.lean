module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.Linarith

/-! # Segment overlap averaged over square orientations

Both projected lengths increase with the segment length on the first
quadrant. Thus the two nonnegative convex overlap factors decrease together,
and their product is convex as well.
-/

@[expose] public section
noncomputable section

open Real MeasureTheory Set
namespace SquarePacking.Piercing.Planar

/-- Area available to the centre of a unit square at given coordinate spans. -/
def overlap (u v : ℝ) := max (1 - u) 0 * max (1 - v) 0

/-- Average over one quarter turn for a segment of length t. -/
def g (t : ℝ) := (2 / π) * ∫ θ in (0 : ℝ)..(π / 2), overlap (t * cos θ) (t * sin θ)

theorem overlap_nonneg (u v : ℝ) : 0 ≤ overlap u v :=
  mul_nonneg (le_max_right ..) (le_max_right ..)

theorem overlap_antitone {u v u' v' : ℝ} (hu : u ≤ u') (hv : v ≤ v') :
    overlap u' v' ≤ overlap u v :=
  mul_le_mul (max_le_max (sub_le_sub_left hu 1) le_rfl)
    (max_le_max (sub_le_sub_left hv 1) le_rfl) (le_max_right ..) (le_max_right ..)

theorem overlap_integrable (t a b : ℝ) :
    IntervalIntegrable (fun θ => overlap (t * cos θ) (t * sin θ)) volume a b :=
  Continuous.intervalIntegrable (by unfold overlap; fun_prop) _ _

theorem g_nonneg (t : ℝ) : 0 ≤ g t := by
  apply mul_nonneg (by positivity : (0 : ℝ) ≤ 2 / π)
  exact intervalIntegral.integral_nonneg pi_div_two_pos.le (fun _ _ => overlap_nonneg _ _)

private theorem quadrant {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 2)) : 0 ≤ cos θ ∧ 0 ≤ sin θ :=
  ⟨cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans hθ.1, hθ.2⟩,
    sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans (by linarith [pi_pos]))⟩

theorem g_antitone : Antitone g := by
  intro s t h
  unfold g
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_on pi_div_two_pos.le
    (overlap_integrable ..) (overlap_integrable ..)
  intro θ hθ
  obtain ⟨hc, hs⟩ := quadrant hθ
  exact overlap_antitone (mul_le_mul_of_nonneg_right h hc) (mul_le_mul_of_nonneg_right h hs)

private theorem factor_convex (c : ℝ) :
    ConvexOn ℝ Set.univ (fun t : ℝ => max (1 - t * c) 0) := by
  have h : ConvexOn ℝ Set.univ (fun t : ℝ => 1 - t * c) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b _ _ hab
    simp only [smul_eq_mul]
    linarith only [hab]
  exact h.sup (convexOn_const 0 convex_univ)

private theorem factor_antitone {c : ℝ} (h : 0 ≤ c) :
    Antitone (fun t : ℝ => max (1 - t * c) 0) :=
  fun _ _ hxy => max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_right hxy h) 1) le_rfl

theorem overlap_convex {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) :
    ConvexOn ℝ Set.univ (fun t : ℝ => overlap (t * c) (t * s)) :=
  (factor_convex c).mul (factor_convex s) (fun _ _ => le_max_right ..)
    (fun _ _ => le_max_right ..)
    (((factor_antitone hc).monovary (factor_antitone hs)).monovaryOn _)

theorem g_convex : ConvexOn ℝ Set.univ g := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul, g]
  rw [mul_left_comm a, mul_left_comm b (2 / π), ← mul_add,
    ← intervalIntegral.integral_const_mul a, ← intervalIntegral.integral_const_mul b,
    ← intervalIntegral.integral_add ((overlap_integrable x _ _).const_mul a)
      ((overlap_integrable y _ _).const_mul b)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_on pi_div_two_pos.le (overlap_integrable ..)
    (((overlap_integrable x _ _).const_mul a).add ((overlap_integrable y _ _).const_mul b))
  intro θ hθ
  obtain ⟨hc, hs⟩ := quadrant hθ
  exact (overlap_convex hc hs).2 (mem_univ x) (mem_univ y) ha hb hab

end SquarePacking.Piercing.Planar
