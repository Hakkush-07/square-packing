module

public import SquarePacking.SquareCovering.Inverse.Trial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The relative inverse law for a prescribed tile count -/

@[expose] public section
noncomputable section

open Filter Asymptotics Set
open scoped Topology

namespace SquarePacking.SquareCovering

namespace Inverse

variable {l : Filter ℕ}

-- Restrict a limit to the indices where a proposed inequality fails.
theorem by_restriction {p : ℕ → Prop}
    (test : ∀ f : Filter ℕ, f ≤ l → (∀ᶠ n in f, ¬ p n) → ∀ᶠ _ in f, False) :
    ∀ᶠ n in l, p n := by
  have h := test (l ⊓ 𝓟 {n | ¬ p n}) inf_le_left
    ((eventually_mem_principal _).filter_mono inf_le_right)
  exact (eventually_inf_principal.mp h).mono fun _ hn => Classical.byContradiction hn

/-- A test side saving more area than its covering excess must be feasible. -/
theorem feasible {T L : ℕ → ℝ} {a c : ℝ} (grow : Tendsto q l atTop)
    (pos : ∀ᶠ n in l, 0 < T n)
    (row : ∀ᶠ n in l, (⌊q n⌋₊ : ℝ) < L n ∧ L n ≤ q n)
    (move : ∀ n, q n - L n = a * T n)
    (price : Tendsto (fun n => excess ⊤ (L n) / (q n * T n)) l (𝓝 c))
    (lt : c < 2 * a) :
    ∀ᶠ n in l, L n ≤ side ⊤ n := by
  have saving := ((trial_ratio grow row).const_add 1).const_mul a
  have cheap := price.eventually_lt saving (by linarith)
  filter_upwards [cheap, row, pos, grow.eventually (eventually_gt_atTop 0)] with n h live pt pq
  have bound := (div_lt_iff₀ (mul_pos pq pt)).mp h
  have area : a * (1 + L n / q n) * (q n * T n) = (n : ℝ) - L n ^ 2 := by
    calc
      _ = a * T n * (q n + L n) := by field_simp
      _ = _ := by rw [← move n, ← q_sq n]; ring
  rw [area, excess] at bound
  have count : (number ⊤ (L n) : ℝ) ≤ n := by linarith only [bound]
  exact (number_le_iff_le_side le_top ((Nat.cast_nonneg _).trans_lt live.1)).mp
    (by exact_mod_cast count)

theorem correction_nonneg {n : ℕ} (p : 0 < q n) : 0 ≤ sideCorrection n :=
  le_min (offset_nonneg n) (mul_pos (half_pos Sharp.coefficient_pos) (scale_pos p)).le

theorem lower (grow : Tendsto q l atTop)
    (apart : Tendsto (fun n => gap n * q n ^ (3 / 7 : ℝ)) l atTop)
    {ε : ℝ} (pe : 0 < ε) (he : ε ≤ 1) :
    ∀ᶠ n in l, (1 - ε) * sideCorrection n ≤ q n - side ⊤ n := by
  apply by_restriction
  intro f sub bad
  have g := grow.mono_left sub
  have row : ∀ᶠ n in f, (⌊q n⌋₊ : ℝ) < side ⊤ n ∧ side ⊤ n ≤ q n := by
    filter_upwards [bad, g.eventually (eventually_gt_atTop 0)] with n h hn
    have lt := (not_le.mp h).trans_le ((mul_le_of_le_one_left (correction_nonneg hn)
      (sub_le_self _ pe.le)).trans (min_le_left ..))
    exact ⟨(sub_lt_sub_iff_left _).mp lt, side_le_sqrt _ _⟩
  let a := (1 - ε) * (Sharp.coefficient / 2)
  have close : ∀ᶠ n in f, q n - side ⊤ n ≤ a * scale n := by
    filter_upwards [bad] with n h
    unfold a
    rw [mul_assoc]
    exact (not_le.mp h).le.trans
      (mul_le_mul_of_nonneg_left (min_le_right ..) (sub_nonneg.mpr he))
  have lt : 2 * a < Sharp.coefficient := by
    unfold a
    nlinarith only [mul_pos pe Sharp.coefficient_pos]
  have high := (relative_price g (apart.mono_left sub) row close).eventually_const_lt lt
  filter_upwards [high, row, close, g.eventually (eventually_gt_atTop 0)] with n cost live le pq
  have big := (lt_div_iff₀ (mul_pos pq (scale_pos pq))).mp cost
  have count : (number ⊤ (side ⊤ n) : ℝ) ≤ n := by
    exact_mod_cast (number_le_iff_le_side le_top ((Nat.cast_nonneg _).trans_lt live.1)).mpr le_rfl
  rw [excess] at big
  linarith only [count, big, q_sq n, mul_le_mul_of_nonneg_left le pq.le,
    sq_nonneg (q n - side ⊤ n)]

theorem upper (grow : Tendsto q l atTop)
    (apart : Tendsto (fun n => gap n * q n ^ (3 / 7 : ℝ)) l atTop)
    {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ n in l, q n - side ⊤ n ≤ (1 + ε) * sideCorrection n := by
  let a := (1 + ε) * (Sharp.coefficient / 2)
  let L (n : ℕ) := q n - a * scale n
  have pa : 0 < a := mul_pos (by positivity) (half_pos Sharp.coefficient_pos)
  have fits : ∀ᶠ n in l, L n ≤ side ⊤ n := by
    apply by_restriction
    intro f sub bad
    have g := grow.mono_left sub
    have pos := (g.eventually (eventually_gt_atTop 0)).mono fun _ h => scale_pos h
    have row : ∀ᶠ n in f, (⌊q n⌋₊ : ℝ) < L n ∧ L n ≤ q n := by
      filter_upwards [bad, pos] with n h p
      exact ⟨(grid n).trans_lt (not_le.mp h), sub_le_self _ (mul_pos pa p).le⟩
    have move (n : ℕ) : q n - L n = a * scale n := sub_sub_cancel ..
    have price := relative_price g (apart.mono_left sub) row
      (Eventually.of_forall fun n => (move n).le)
    have lt : Sharp.coefficient < 2 * a := by
      unfold a
      nlinarith only [mul_pos pe Sharp.coefficient_pos]
    filter_upwards [bad, feasible g pos row move price lt] with n h le using h le
  filter_upwards [fits] with n h
  rw [sideCorrection, mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ((within_row n).2.trans (le_mul_of_one_le_left (offset_nonneg n)
    (le_add_of_nonneg_right pe.le))) ?_
  rw [← mul_assoc]
  exact sub_le_comm.mp h

theorem relative (grow : Tendsto q l atTop)
    (apart : Tendsto (fun n => gap n * q n ^ (3 / 7 : ℝ)) l atTop) :
    (fun n => q n - side ⊤ n) ~[l] sideCorrection := by
  apply IsLittleO.of_bound
  intro ε pe
  let e := min ε 1
  have ep : 0 < e := lt_min pe zero_lt_one
  filter_upwards [lower grow apart ep (min_le_right ..), upper grow apart ep,
    grow.eventually (eventually_gt_atTop 0)] with n lo hi hn
  have p := correction_nonneg hn
  rw [Pi.sub_apply, Real.norm_of_nonneg p, Real.norm_eq_abs, abs_le]
  have le := mul_le_mul_of_nonneg_right (min_le_left ε 1) p
  constructor <;> linarith only [lo, hi, le]

end Inverse

/-- Relative inversion when the distance from the area side to the
next larger integer dominates the transition scale. At a square count
the little-o formulation allows both sides to be zero. -/
theorem side_relative {ι : Type*} {l : Filter ι} {n : ι → ℕ} (grow : Tendsto n l atTop)
    (apart : Tendsto (fun i => Inverse.gap (n i) * Real.sqrt (n i : ℝ) ^ (3 / 7 : ℝ)) l atTop) :
    (fun i => Real.sqrt (n i : ℝ) - side ⊤ (n i)) ~[l] (fun i => sideCorrection (n i)) :=
  (Inverse.relative (Inverse.q_grows.mono_left grow) (tendsto_map' apart)).comp_tendsto tendsto_map

/-- For nonsquare counts the reference term is positive, so the
relative inversion can also be stated as an ordinary ratio limit. -/
theorem side_relative_limit {ι : Type*} {l : Filter ι} {n : ι → ℕ} (grow : Tendsto n l atTop)
    (ns : ∀ᶠ i in l, ¬ IsSquare (n i))
    (apart : Tendsto (fun i => Inverse.gap (n i) * Real.sqrt (n i : ℝ) ^ (3 / 7 : ℝ)) l atTop) :
    Tendsto (fun i => (Real.sqrt (n i : ℝ) - side ⊤ (n i)) / sideCorrection (n i)) l (𝓝 1) := by
  have pos : ∀ᶠ i in l, sideCorrection (n i) ≠ 0 := by
    filter_upwards [ns, (Inverse.q_grows.comp grow).eventually (eventually_gt_atTop 0)]
      with i hi pq
    have p : 0 < Inverse.offset (n i) := by
      apply (Inverse.offset_nonneg _).lt_of_ne
      intro h
      have eq := sub_eq_zero.mp h.symm
      apply hi
      refine ⟨⌊Inverse.q (n i)⌋₊, ?_⟩
      have sq := Inverse.q_sq (n i)
      rw [eq, pow_two] at sq
      exact_mod_cast sq.symm
    exact (lt_min p (mul_pos (half_pos Sharp.coefficient_pos)
      (Inverse.scale_pos (n := n i) pq))).ne'
  exact (isEquivalent_iff_tendsto_one pos).mp (side_relative grow apart)

end SquarePacking.SquareCovering
