module

public import SquarePacking.WastedSpace.TailProfiles.Count
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Limits at every exponent by dominated convergence -/

@[expose] public section
noncomputable section

open Filter

namespace SquarePacking.WastedSpace.TailProfiles

open Tails Topology

variable {K D b : ℝ} {c : ℝ → ℝ} {S : ℝ → Finset ℝ}

def Exhausts (S : ℝ → Finset ℝ) (c : ℝ → ℝ) :=
  ∀ j, c j ≠ 0 → ∀ᶠ L in atTop, j ∈ S L

private theorem decay {j : ℝ} (h : j < b) :
    Tendsto (fun L => weight L b / weight L j) atTop (𝓝 0) := by
  have t := ((small (sub_pos.mpr h)).sqrt.pow 3)
  simp only [Real.sqrt_zero, zero_pow (by decide : 3 ≠ 0)] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with L hl
  unfold weight root
  rw [← div_pow, ← Real.sqrt_div (threshold_pos hl b).le, threshold, threshold, threshold,
    ← Real.rpow_sub hl, neg_sub, neg_sub_neg]

/-- Earlier exponents disappear term by term, even for a dense set of targets. -/
theorem predicted (p : Profile c) (bd : Budget c K) (all : Exhausts S c) (b : ℝ) :
    Tendsto (fun L => prediction c (S L) L b * weight L b / cost L ^ 2) atTop
      (𝓝 (c b)) := by
  let f (L j : ℝ) := if j ∈ S L ∧ threshold L b ≤ threshold L j
    then c j * (weight L b / weight L j) else 0
  let g (j : ℝ) := if j = b then c j else 0
  have point (j) : Tendsto (fun L => f L j) atTop (𝓝 (g j)) := by
    by_cases cj : c j = 0
    · simp [f, g, cj]
    rcases lt_trichotomy j b with h | rfl | h
    · have t := (decay h).const_mul (c j)
      rw [mul_zero] at t
      rw [show g j = 0 by simp [g, h.ne]]
      apply t.congr'
      filter_upwards [all j cj, separate h 1] with L hj sep
      rw [one_mul] at sep
      simp [f, hj, sep.le]
    · apply tendsto_const_nhds.congr'
      filter_upwards [all j cj, eventually_gt_atTop 0] with L hj hl
      simp [f, g, hj, (weight_pos hl j).ne']
    · apply tendsto_const_nhds.congr'
      filter_upwards [separate h 1] with L sep
      rw [one_mul] at sep
      simp [f, g, h.ne', sep.not_ge]
  have dom : ∀ᶠ L in atTop, ∀ j, ‖f L j‖ ≤ c j := by
    filter_upwards [eventually_gt_atTop 0] with L hl j
    simp only [Real.norm_eq_abs, f]
    split
    · next hj =>
        rw [abs_of_nonneg (mul_nonneg (p.1 _) (div_nonneg (weight_pos hl _).le
          (weight_pos hl _).le))]
        exact mul_le_of_le_one_right (p.1 _) ((div_le_one (weight_pos hl _)).mpr
          (pow_le_pow_left₀ (root_pos hl _).le (Real.sqrt_le_sqrt hj.2) 3))
    · rw [abs_zero]
      exact p.1 j
  have conv := tendsto_tsum_of_dominated_convergence (bd.total p) point dom
  rw [tsum_eq_single b (fun j hj => by simp [g, hj]), show g b = c b by simp [g]] at conv
  apply conv.congr'
  filter_upwards [eventually_gt_atTop 0] with L hl
  rw [tsum_eq_sum (s := S L) (fun j hj => by simp [f, hj]), prediction,
    Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [f, hj, true_and]
  split
  · unfold target
    have := (cost_pos hl).ne'
    have := (weight_pos hl j).ne'
    field_simp
  · simp

def Accurate {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (c : ℝ → ℝ) (F : Finset ℝ)
    (K D : ℝ) :=
  ∀ b ∈ Domain, |(P.tiltTail (threshold L b) : ℝ) - prediction c F L b| ≤
    errorFactor K D * cost L ^ 2

theorem converge {ι : Type*} [Preorder ι] {L : ι → ℝ} (large : Tendsto L atTop atTop)
    {n : ι → ℕ} {P : ∀ i, Packing (Fin (n i)) (L i) (L i)}
    (p : Profile c) (bd : Budget c K) (all : Exhausts S c)
    (ok : ∀ᶠ i in atTop, Accurate (P i) c (S (L i)) K D) (hb : b ∈ Domain) :
    Tendsto (fun i => ratio (P i) b) atTop (𝓝 (c b)) := by
  have main := (predicted p bd all b).comp large
  have err : Tendsto (fun i => errorFactor K D * weight (L i) b) atTop (𝓝 0) := by
    simpa [weight, root, Function.comp_def] using
      (((small hb.1).comp large).sqrt.pow 3).const_mul (errorFactor K D)
  have lo := main.sub err
  have hi := main.add err
  rw [sub_zero] at lo
  rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  all_goals
    filter_upwards [ok, large.eventually (eventually_gt_atTop 0)] with i h hl
    have e := mul_le_mul_of_nonneg_right (h b hb) (weight_pos hl b).le
    have d := cost_pos hl
    simp only [Function.comp_apply, ratio]
    field_simp
    rcases abs_le.mp (show |((P i).tiltTail (threshold (L i) b) : ℝ) * weight (L i) b -
        prediction c (S (L i)) (L i) b * weight (L i) b| ≤
          errorFactor K D * cost (L i) ^ 2 * weight (L i) b by
        rwa [← sub_mul, abs_mul, abs_of_pos (weight_pos hl b)]) with ⟨u, v⟩
    linarith only [u, v]

end SquarePacking.WastedSpace.TailProfiles
