module

public import SquarePacking.Piercing.Planar.Charge
public import SquarePacking.Piercing.Planar.Overlap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FinCases

/-! # Moving-square contributions of an oriented triangle

The edge directions follow a traversal of the triangle. Their signed
projections sum to zero, so half the sum of the three absolute projections
is the width. Rotating through a quarter turn removes each edge's phase.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking MeasureTheory

open Real Set intervalIntegral

/-- A triangular face with its side lengths in increasing order. The
circumradius bound is written as abc ≤ 2√2 A to avoid division. -/
structure Face where
  a : ℝ
  b : ℝ
  c : ℝ
  A : ℝ
  angle : Fin 3 → ℝ
  nonneg : 0 ≤ a
  ab : a ≤ b
  bc : b ≤ c
  pos : 0 < A
  heron : Heron a b c A
  radius : a * b * c ≤ 2 * √2 * A
  closed : ∀ θ : ℝ, ∑ i : Fin 3, ![a, b, c] i * cos (θ + angle i) = 0

def mean (f : ℝ → ℝ) := (2 / π) * ∫ θ in (0 : ℝ)..(π / 2), f θ

theorem mean_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (le : ∀ θ, f θ ≤ g θ) :
    mean f ≤ mean g := by
  exact mul_le_mul_of_nonneg_left (integral_mono_on pi_div_two_pos.le
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) (fun θ _ => le θ)) (by positivity)

theorem mean_const (r : ℝ) : mean (fun _ => r) = r := by
  rw [mean, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

private theorem segment_mean (t α : ℝ) :
    mean (fun θ => overlap (t * |cos (θ + α)|) (t * |sin (θ + α)|)) = g t := by
  let F (θ : ℝ) := overlap (t * |cos θ|) (t * |sin θ|)
  have period : Function.Periodic F (π / 2) := by
    intro θ
    simp only [F, cos_add_pi_div_two, sin_add_pi_div_two, abs_neg, overlap]
    exact mul_comm _ _
  change 2 / π * (∫ θ in (0 : ℝ)..(π / 2), F (θ + α)) = _
  rw [integral_comp_add_right, zero_add, add_comm _ α,
    period.intervalIntegral_add_eq α 0, zero_add, g]
  congr 1
  apply integral_congr
  rw [uIcc_of_le pi_div_two_pos.le]
  intro θ h
  have hc := cos_nonneg_of_mem_Icc (show θ ∈ Icc (-(π / 2)) (π / 2) from
    ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans h.1, h.2⟩)
  have hs := sin_nonneg_of_nonneg_of_le_pi h.1 (h.2.trans (by linarith [pi_pos]))
  simp only [F, abs_of_nonneg hc, abs_of_nonneg hs]

private theorem balanced {x y z : ℝ} (h : x + y + z = 0) :
    |x| + |y| + |z| = 2 * |x| ∨ |x| + |y| + |z| = 2 * |y| ∨ |x| + |y| + |z| = 2 * |z| := by
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> first | left; linarith | right; left; linarith | right; right; linarith

namespace Face

variable (T : Face)

def side : Fin 3 → ℝ := ![T.a, T.b, T.c]

def height : Fin 3 → ℝ :=
  ![sideHeight T.a T.b T.c T.A, sideHeight T.b T.a T.c T.A, sideHeight T.c T.a T.b T.A]

def u (θ : ℝ) (i : Fin 3) := T.side i * |cos (θ + T.angle i)|
def v (θ : ℝ) (i : Fin 3) := T.side i * |sin (θ + T.angle i)|

def width (θ : ℝ) := (∑ i, T.u θ i) / 2
def spanY (θ : ℝ) := (∑ i, T.v θ i) / 2

/-- The area of the centres giving a triple hit, at one orientation. -/
def triple (θ : ℝ) := overlap (T.width θ) (T.spanY θ)
def f := mean T.triple
def S := g T.a + g T.b + g T.c - 2 * T.f
def correction := triangleCharge T.a T.b T.c T.A
def score := T.A + T.S + T.correction

theorem side_nonneg (i : Fin 3) : 0 ≤ T.side i := by
  fin_cases i
  · exact T.nonneg
  · exact T.nonneg.trans T.ab
  · exact T.nonneg.trans (T.ab.trans T.bc)

theorem u_nonneg (θ : ℝ) (i : Fin 3) : 0 ≤ T.u θ i :=
  mul_nonneg (T.side_nonneg i) (abs_nonneg _)

theorem v_nonneg (θ : ℝ) (i : Fin 3) : 0 ≤ T.v θ i :=
  mul_nonneg (T.side_nonneg i) (abs_nonneg _)

theorem u_balance (θ : ℝ) : ∃ i, ∑ j, T.u θ j = 2 * T.u θ i := by
  have h := T.closed θ
  change ∑ i, T.side i * cos (θ + T.angle i) = 0 at h
  rw [Fin.sum_univ_three] at h
  have e := balanced h
  simp only [abs_mul, abs_of_nonneg (T.side_nonneg _)] at e
  rw [Fin.sum_univ_three]
  exact e.elim (fun h => ⟨0, h⟩) (fun h => h.elim (fun h => ⟨1, h⟩) (fun h => ⟨2, h⟩))

theorem v_balance (θ : ℝ) : ∃ i, ∑ j, T.v θ j = 2 * T.v θ i := by
  have e : T.v θ = T.u (θ - π / 2) := by
    funext i
    rw [u, v, show θ - π / 2 + T.angle i = θ + T.angle i - π / 2 by ring,
      cos_sub_pi_div_two]
  rw [e]
  exact T.u_balance _

theorem length_sq (θ : ℝ) (i : Fin 3) :
    T.u θ i ^ 2 + T.v θ i ^ 2 = T.side i ^ 2 := by
  rw [u, v, mul_pow, mul_pow, sq_abs, sq_abs, ← mul_add, cos_sq_add_sin_sq, mul_one]

theorem triple_continuous : Continuous T.triple := by
  unfold triple overlap width spanY u v
  fun_prop

theorem edge_mean (i : Fin 3) : mean (fun θ => overlap (T.u θ i) (T.v θ i)) = g (T.side i) :=
  segment_mean _ _

private theorem le_half_sum {w : Fin 3 → ℝ} (hw : ∀ j, 0 ≤ w j)
    (h : ∃ j, ∑ i, w i = 2 * w j) (i : Fin 3) : w i ≤ (∑ j, w j) / 2 := by
  obtain ⟨j, hj⟩ := h
  by_cases e : i = j
  · rw [e]; linarith only [hj]
  have hs := Finset.sum_le_sum_of_subset_of_nonneg
    (show ({i, j} : Finset (Fin 3)) ⊆ Finset.univ from Finset.subset_univ _)
    (fun k _ _ => hw k)
  rw [Finset.sum_pair e] at hs
  linarith only [hj, hs]

theorem f_le_g : T.f ≤ g T.c := by
  change T.f ≤ g (T.side 2)
  rw [← T.edge_mean]
  refine mean_mono T.triple_continuous (by unfold overlap u v; fun_prop) ?_
  intro θ
  exact overlap_antitone (le_half_sum (T.u_nonneg θ) (T.u_balance θ) 2)
    (le_half_sum (T.v_nonneg θ) (T.v_balance θ) 2)

end Face

end SquarePacking.Piercing.Planar
