module

public import SquarePacking.WastedSpace.TailProfiles.Tails
import Mathlib.Tactic.Linarith

/-! # Passing from finite separated thresholds to arbitrary lower limits -/

@[expose] public section
noncomputable section

open Filter

namespace SquarePacking.WastedSpace.TailProfiles

open Real Tails

variable {K C L : ℝ} {c : ℝ → ℝ} {S : Finset ℝ} {n : ℕ}

theorem separate_set (S : Finset ℝ) : ∀ᶠ L in atTop,
    Set.InjOn (threshold L) (S : Set ℝ) ∧ Separated (S.image (threshold L)) := by
  have odds (a b : ℝ) :
      ∀ᶠ L in atTop, a < b → 2 * threshold L b < threshold L a := by
    by_cases h : a < b
    · exact (separate h 2).mono fun _ s _ => s
    · simp [h]
  have all := (eventually_all_finset S).mpr fun a _ =>
    (eventually_all_finset S).mpr fun b _ => odds a b
  filter_upwards [all, eventually_gt_atTop 0] with L pair hl
  constructor
  · intro a ha b hb e
    rcases lt_trichotomy a b with h | h | h
    · linarith [pair a ha b hb h, threshold_pos hl b]
    · exact h
    · linarith [pair b hb a ha h, threshold_pos hl a]
  intro x hx y hy lt
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  rcases lt_trichotomy a b with h | rfl | h
  · linarith [pair a ha b hb h, threshold_pos hl b]
  · exact (lt_irrefl _ lt).elim
  · exact (pair b hb a ha h).le

theorem root_ratio (hl : 0 < L) (P : Packing (Fin n) L L) (b : ℝ) :
    √(ratio P b) * cost L = mass (threshold L b) * √(P.tiltTail (threshold L b)) := by
  have wp := weight_pos hl b
  rw [ratio, sqrt_div (by positivity), sqrt_sq (cost_pos hl).le,
    div_mul_cancel₀ _ (cost_pos hl).ne', sqrt_mul (Nat.cast_nonneg _), mul_comm]
  rfl

theorem ratios (bound : TailBound K) (hc : 1 ≤ C) (hs : ∀ b ∈ S, b ∈ Domain) :
    ∀ᶠ L in atTop, ∀ {n : ℕ} (P : Packing (Fin n) L L), P.waste ≤ C * cost L →
      ∑ b ∈ S, √(ratio P b) ≤ K * C := by
  filter_upwards [separate_set S, eventually_ge_atTop 1] with L sep hl n P hw
  have lp := zero_lt_one.trans_le hl
  have cl : 1 ≤ cost L := one_le_rpow hl (by norm_num)
  have ok : 1 ≤ C * cost L := one_le_mul_of_one_le_of_one_le hc cl
  have lower (b) (hb : b ∈ S) : 1 ≤ C * cost L * (√(threshold L b)) ^ 3 := by
    have h := pow_le_pow_left₀ zero_le_one (scale_lower hl (hs _ hb)) 3
    rw [one_pow, mul_pow, (powers lp).2.1, mul_comm] at h
    rw [mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hc h
  have h := bound P lp.le ok hw _ sep.2 (by
    intro y hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨threshold_pos lp _, lower b hb⟩)
  apply le_of_mul_le_mul_right _ (cost_pos lp)
  rw [Finset.sum_image sep.1] at h
  rw [Finset.sum_mul, mul_assoc]
  simpa only [root_ratio lp] using h

/-- The converse needs only a lower limit at each individual exponent.
The index can run over all real sides or a specified sequence. -/
theorem necessary {ι : Type*} [Preorder ι] [NeBot (atTop : Filter ι)]
    {l : ι → ℝ} {m : ι → ℕ} (P : ∀ i, Packing (Fin (m i)) (l i) (l i))
    (large : Tendsto l atTop atTop) (bound : TailBound K) (hk : 0 ≤ K)
    (hc : 1 ≤ C) (hw : ∀ᶠ i in atTop, (P i).waste ≤ C * cost (l i))
    (p : Profile c) (lo : ∀ b ∈ Domain, c b ≤ liminf (fun i => ratio (P i) b) atTop) :
    Budget c (K * C) := by
  classical
  have kp := mul_nonneg hk (zero_le_one.trans hc)
  intro F
  let S := F.filter fun b => c b ≠ 0
  have hs (b) (hb : b ∈ S) : b ∈ Domain := p.2 b (Finset.mem_filter.mp hb).2
  suffices h : ∑ b ∈ S, √(c b) ≤ K * C by
    rw [Finset.sum_subset (Finset.filter_subset _ F) (by
      intro b hb h
      have z : c b = 0 := by_contra fun ne => h (Finset.mem_filter.mpr ⟨hb, ne⟩)
      rw [z, sqrt_zero])] at h
    exact h
  let Z := ∑ b ∈ S, √(c b)
  by_contra! bad
  have zp : 0 < Z := kp.trans_lt bad
  obtain ⟨a, ha, au⟩ := exists_between (show K * C / Z < 1 from (div_lt_one zp).mpr bad)
  have ap := (div_nonneg kp zp.le).trans_lt ha
  have point (b) (hb : b ∈ S) :
      ∀ᶠ i in atTop, a * √(c b) ≤ √(ratio (P i) b) := by
    have cp := lt_of_le_of_ne (p.1 b) (Ne.symm (Finset.mem_filter.mp hb).2)
    have lim := lo b (hs b hb)
    have lt : (a * √(c b)) ^ 2 < c b := by
      rw [mul_pow, sq_sqrt cp.le]
      exact mul_lt_of_lt_one_left cp (by nlinarith)
    have nn : ∀ᶠ i in atTop, 0 ≤ ratio (P i) b := by
      filter_upwards [large.eventually (eventually_gt_atTop 0)] with i hl
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (weight_pos hl b).le) (sq_nonneg _)
    filter_upwards [eventually_lt_of_lt_liminf (lt.trans_le lim) ⟨0, nn⟩, nn] with i hi h
    exact (le_sqrt (by positivity) h).mpr hi.le
  obtain ⟨i, pt, top, wi⟩ := ((eventually_all_finset S).mpr point |>.and
    ((large.eventually (ratios bound hc hs)).and hw)).exists
  have h := (Finset.sum_le_sum pt).trans (top (P i) wi)
  rw [← Finset.mul_sum] at h
  exact (not_lt_of_ge h) ((div_lt_iff₀ zp).mp ha)

end SquarePacking.WastedSpace.TailProfiles
