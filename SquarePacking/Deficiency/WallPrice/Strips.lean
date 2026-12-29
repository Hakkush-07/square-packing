module

public import SquarePacking.Deficiency.WallPrice.Columns
public import SquarePacking.Deficiency.WallPrice.Account
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sum the jump prices before taking limits

Each strip uses its own nonzero columns. The overlap in the
larger height intervals is only within a single strip, where
adjacent time spans have additive costs. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPrice

open WastedSpace.SharpWaste

open Sampling Charging

variable {ι : Type} {tile : ι → UnitSquare} {δ W μ : ℝ} {J : Finset ℤ}
    {q w : Point → ℝ≥0∞} {y t s h E : ℝ}
    {Q : ↥J → Tube tile δ} {T : ↥J → Work}
    {X : Type*} [LinearOrder X] {m : ℕ} {l r : ℕ → Option X}
    {α : Type} {I : Finset α} {S : α → Set ℝ} {a : α → ℝ} {R ρ v : ℝ}

private theorem rescale {z : ℝ} (pr : 0 < R) (a v ρ : ℝ) :
    ENNReal.ofReal (4 * Real.sqrt (8 * |z|)) *
      volume (interval a R ((1 - ρ) * ρ) v) =
    ENNReal.ofReal R * (ENNReal.ofReal (1 - ρ) * ENNReal.ofReal ρ *
      ENNReal.ofReal (4 * Real.sqrt 8)) * ENNReal.ofReal (Real.sqrt |z|) := by
  rw [interval_length pr,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 8),
    ← mul_assoc (4:ℝ), ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.sqrt 8)]
  by_cases h : 0 ≤ 1 - ρ
  · rw [ENNReal.ofReal_mul h]
    ac_rfl
  have p : 0 ≤ ρ := by linarith
  rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) p),
    ENNReal.ofReal_of_nonpos (le_of_not_ge h)]
  simp

/-- The measure on the right is independent of the columns that
survive at this height. It is the projection of the full time span. -/
theorem sum_strips (mq : Measurable q) (mw : Measurable w)
    (pr : 0 < R) (small : ρ ≤ 1)
    (inside : ∀ i ∈ I, interval (a i) R ρ v ⊆ S i)
    (x : X → ℝ) (u : α → X → ℝ) (ok : α → Point → Prop) (err : α → ℝ≥0∞)
    (yt : y ≤ t) (ordered : (columns m l ++ columns m r).Pairwise (fun i j => x i ≤ x j))
    (first : ∀ i ∈ I, ok i (y, 0)) (last : ∀ i ∈ I, ok i (t, 0))
    (keep : ∀ i ∈ I, ∀ j ∈ columns m l ++ columns m r, u i j ≠ 0 →
      x j ∈ Icc y t ∧ ok i (x j, u i j)) :
    let C := account Q T W μ q w s h E
    let Z := project (C y t) I S a R
    let cost := 4 * Real.sqrt 8 * ∑ i ∈ I, jumps m l r (u i)
    (∀ i ∈ I, ∀ p q : Point, ok i p → ok i q → p.1 ≤ q.1 → p.2 ≠ q.2 →
      ENNReal.ofReal (4 * Real.sqrt (8 * |q.2 - p.2|)) *
        volume (interval (a i) R ((1 - ρ) * ρ) v) ≤
      ENNReal.ofReal R * (∫⁻ z in interval (a i) R ρ v, C p.1 q.1 z) + err i) →
    ENNReal.ofReal ((1 - ρ) * cost) * ENNReal.ofReal ρ ≤
      Z (Icc (v - ρ / 2) (v + ρ / 2)) +
      (∑ i ∈ I, (((columns m l ++ columns m r).length : ℝ≥0∞) + 1) * err i) /
        ENNReal.ofReal R := by
  intro C Z cost pay
  have nz := (ENNReal.ofReal_pos.mpr pr).ne'
  apply (ENNReal.mul_le_mul_iff_right nz ENNReal.ofReal_ne_top).mp
  unfold Z cost
  rw [project_interval pr inside,mul_add (ENNReal.ofReal R) _ (_ / _),
    ENNReal.mul_div_cancel nz ENNReal.ofReal_ne_top]
  conv_rhs => rw [Finset.mul_sum,← Finset.sum_add_distrib]
  rw [ENNReal.ofReal_mul (sub_nonneg.mpr small),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.sqrt 8),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => jumps_nonneg ..),
    Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  let A := ENNReal.ofReal R * (ENNReal.ofReal (1 - ρ) * ENNReal.ofReal ρ *
    ENNReal.ofReal (4 * Real.sqrt 8))
  let B := interval (a i) R ρ v
  let c := fun x y => ENNReal.ofReal R * ∫⁻ z in B, C x y z
  have add (x u y) (xu : x ≤ u) (uy : u ≤ y) : c x u + c u y = c x y := by
    unfold c C account
    rw [← mul_add,density_rectangle Q T mq mw _ _ _ B x u y xu uy]
  have step (p q : Point) (mp : ok i p) (mq : ok i q) (pq : p.1 ≤ q.1) :
      A * ENNReal.ofReal (Real.sqrt |q.2 - p.2|) ≤ c p.1 q.1 + err i := by
    by_cases eq : p.2 = q.2
    · simp [eq]
    rw [show A * _ = _ from (rescale (z := q.2 - p.2) pr (a i) v ρ).symm]
    exact pay i hi p q mp mq pq eq
  apply le_trans _ (sum_columns (x := x) (u := u i) (l := l) (r := r) (m := m)
    (ok i) add step (first i hi) (last i hi) yt ordered (keep i hi))
  unfold A
  exact le_of_eq (by ac_rfl)

end SquarePacking.Deficiency.WallPrice
