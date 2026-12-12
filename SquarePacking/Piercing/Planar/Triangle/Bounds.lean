module

public import SquarePacking.Piercing.Planar.Triangle.Face
public import SquarePacking.Piercing.Planar.Triangle.Acute
public import SquarePacking.Piercing.Planar.Triangle.Curves
public import SquarePacking.Piercing.Planar.Triangle.Eliminate
import Mathlib.Tactic.FinCases

/-! # From the moving-square integral to bounds in two real variables -/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking MeasureTheory

open Real

theorem mean_sum {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) :
    mean (fun θ => ∑ i, f i θ) = ∑ i, mean (f i) := by
  simp only [mean, intervalIntegral.integral_finsetSum
    (f := f) (fun i _ => (hf i).intervalIntegrable _ _), Finset.mul_sum]

namespace Face
variable (T : Face)

theorem c_nonneg : 0 ≤ T.c := T.nonneg.trans (T.ab.trans T.bc)
theorem c_le : T.c ≤ √2 := by
  have h := T.heron.area_le T.nonneg (T.nonneg.trans T.ab)
  apply le_of_mul_le_mul_left _ (by linarith only [h, T.pos] : 0 < T.a * T.b)
  linarith only [T.radius, mul_le_mul_of_nonneg_right h (sqrt_nonneg 2)]

/-- The tables for long sides use the parameter `x = c² - 1`. -/
theorem long_parameter (hc : 1 < T.c) : 0 ≤ T.c ^ 2 - 1 ∧ T.c ^ 2 - 1 ≤ 1 := by
  constructor
  · linarith only [pow_le_pow_left₀ zero_le_one hc.le 2]
  · linarith only [pow_le_pow_left₀ T.c_nonneg T.c_le 2, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem side_le (i : Fin 3) : T.side i ≤ T.c := by
  fin_cases i
  · exact T.ab.trans T.bc
  · exact T.bc
  · exact le_rfl

theorem projections_heron (θ : ℝ) :
    16 * T.A ^ 2 = 4 * sideSq (T.u θ) (T.v θ) 0 * sideSq (T.u θ) (T.v θ) 1 -
      (sideSq (T.u θ) (T.v θ) 0 + sideSq (T.u θ) (T.v θ) 1 -
        sideSq (T.u θ) (T.v θ) 2) ^ 2 := by
  simp only [sideSq, T.length_sq]
  exact T.heron

theorem acute_angles (h : T.c ^ 2 < T.a ^ 2 + T.b ^ 2) (θ : ℝ) :
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → k ≠ i →
      sideSq (T.u θ) (T.v θ) i < sideSq (T.u θ) (T.v θ) j + sideSq (T.u θ) (T.v θ) k := by
  intro i j k hij hjk hki
  simp only [sideSq, T.length_sq]
  have ab := pow_le_pow_left₀ T.nonneg T.ab 2
  have bc := pow_le_pow_left₀ (T.nonneg.trans T.ab) T.bc 2
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | contradiction | simp [side]; linarith only [ab, bc, h]

def contribution (θ : ℝ) :=
  (∑ i, overlap (T.u θ i) (T.v θ i)) - 2 * T.triple θ

theorem contribution_continuous : Continuous T.contribution := by
  have h := T.triple_continuous
  unfold contribution overlap u v
  fun_prop

theorem mean_contribution : mean T.contribution = T.S := by
  let f₁ (i : Fin 3) (θ : ℝ) := overlap (T.u θ i) (T.v θ i)
  have cont (i) : Continuous (f₁ i) := by unfold f₁ overlap u v; fun_prop
  have ha : Continuous fun θ => ∑ i, f₁ i θ := by fun_prop
  have hb : Continuous fun θ => 2 * T.triple θ := continuous_const.mul T.triple_continuous
  have split : mean T.contribution = mean (fun θ => ∑ i, f₁ i θ) - 2 * T.f := by
    unfold contribution mean
    rw [intervalIntegral.integral_sub (ha.intervalIntegrable _ _)
      (hb.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    unfold f mean f₁
    ring
  rw [split, mean_sum f₁ cont, Fin.sum_univ_three]
  simp only [f₁, edge_mean]
  rfl

theorem f_le_F : T.f ≤ F T.A := by
  rw [← mean_const (F T.A)]
  refine mean_mono T.triple_continuous continuous_const ?_
  intro θ
  have box : 2 * T.A ≤ T.width θ * T.spanY θ := area_le_box
    (T.u_nonneg θ) (T.v_nonneg θ) (T.u_balance θ) (T.v_balance θ) (T.projections_heron θ)
  have u : 0 ≤ T.width θ := div_nonneg (Finset.sum_nonneg (fun i _ => T.u_nonneg θ i)) (by norm_num)
  have v : 0 ≤ T.spanY θ := div_nonneg (Finset.sum_nonneg (fun i _ => T.v_nonneg θ i)) (by norm_num)
  rw [triple, overlap, F]
  by_cases hu : T.width θ ≤ 1
  · by_cases hv : T.spanY θ ≤ 1
    · have hs : √(2 * T.A) ≤ (T.width θ + T.spanY θ) / 2 := by
        apply sqrt_le_iff.mpr
        exact ⟨by positivity, by linarith only [box, sq_nonneg (T.width θ - T.spanY θ)]⟩
      rw [max_eq_left (sub_nonneg.mpr hu), max_eq_left (sub_nonneg.mpr hv)]
      have le : 0 ≤ 1 - (T.width θ + T.spanY θ) / 2 := by linarith only [hu, hv]
      refine le_trans ?_ (pow_le_pow_left₀ le
        ((sub_le_sub_left hs 1).trans (le_max_left ..)) 2)
      linarith only [sq_nonneg (T.width θ - T.spanY θ)]
    · rw [max_eq_right (by linarith : 1 - T.spanY θ ≤ 0), mul_zero]
      exact sq_nonneg _
  · rw [max_eq_right (by linarith : 1 - T.width θ ≤ 0), zero_mul]
    exact sq_nonneg _

theorem branches (h : 1 < T.c) :
    lower (T.c ^ 2 - 1) T.A ≤ T.A + T.S ∧ upperBranch (T.c ^ 2 - 1) T.A ≤ T.A + T.S := by
  have he := eliminate_sides T.nonneg T.ab T.bc h T.c_le T.heron
  have base : B (T.c ^ 2 - 1) T.A ≤ T.A + g T.a + g T.b := by
    rw [B, ← le_sub_iff_add_le', div_le_iff₀ pi_pos]
    linarith only [he]
  have hg : G (T.c ^ 2 - 1) = g T.c := by
    rw [G, add_sub_cancel, sqrt_sq T.c_nonneg]
  rw [lower, upperBranch, S, hg]
  constructor <;> linarith only [base, T.f_le_F, T.f_le_g]

end Face

end SquarePacking.Piercing.Planar
