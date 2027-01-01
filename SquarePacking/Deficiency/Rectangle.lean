module

public import SquarePacking.Deficiency.Rectangle.Padding
public import SquarePacking.Deficiency.Asymptotics
public import SquarePacking.WastedSpace.TwoSided
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Rectangle deficiency and the shorter side

Shortening the width costs at least a constant times the three-eighths
power of the height. Conversely we can pad a smaller square with complete
columns. Taking the better direction gives uniform bounds in the shorter
side. For fixed height, the width cost eventually attains its minimum and
the cost of shortening the height grows without bound.
-/

public section

open Filter Asymptotics

namespace SquarePacking.Deficiency

/-- The cost of shortening the width has a lower bound independent of the width. -/
theorem horizontalDeficiency_three_eighths_lower :
    ∃ c > (0 : ℝ), ∀ {a b : ℕ}, 0 < a → 0 < b →
      c * (b : ℝ) ^ (3 / 8 : ℝ) ≤ horizontalDeficiency a b := by
  obtain ⟨c, hc, lower⟩ := WastedSpace.strict_width_waste
  refine ⟨c, hc, ?_⟩
  intro a b ha hb
  obtain ⟨x, -, hx, ⟨P⟩⟩ := (le_compressedPackingNumber_iff (b := b) ha).mp le_rfl
  have h := lower (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb) hx le_rfl P
  have one : (1 : ℝ) ≤ b := by exact_mod_cast hb
  rw [horizontalDeficiency_real]
  simpa only [WastedSpace.leftFract_natCast, mul_one,
    min_eq_right (Real.rpow_le_self_of_one_le one (by norm_num : (3 / 8 : ℝ) ≤ 1))] using h

theorem rectangleDeficiency_three_eighths_lower :
    ∃ c > (0 : ℝ), ∀ {a b : ℕ}, 0 < a → 0 < b →
      c * ((min a b : ℕ) : ℝ) ^ (3 / 8 : ℝ) ≤ (rectangleDeficiency a b : ℝ) := by
  obtain ⟨c, hc, lower⟩ := horizontalDeficiency_three_eighths_lower
  refine ⟨c, hc, ?_⟩
  intro a b ha hb
  have mono {u v : ℕ} (h : u ≤ v) :
      c * (u : ℝ) ^ (3 / 8 : ℝ) ≤ c * (v : ℝ) ^ (3 / 8 : ℝ) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr h) (by norm_num)) hc.le
  conv_rhs => rw [rectangleDeficiency, Nat.cast_min]
  exact le_min ((mono (min_le_right ..)).trans (lower ha hb))
    ((mono (min_le_left ..)).trans (lower hb ha))

theorem rectangleDeficiency_three_eighths_upper {a b : ℕ} (h : 10000 ^ 8 ≤ min a b) :
    (rectangleDeficiency a b : ℝ) ≤ 18000 * ((min a b : ℕ) : ℝ) ^ (3 / 8 : ℝ) := by
  have pos : 0 < min a b := lt_of_lt_of_le (by decide) h
  have le := rectangleDeficiency_le_packingDeficiency
    (pos.trans_le (min_le_left ..)) (pos.trans_le (min_le_right ..))
  exact (Nat.cast_le.mpr le).trans (packingDeficiency_three_eighths_upper h)

private theorem three_eighths_growth {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ => c * (k : ℝ) ^ (3 / 8 : ℝ)) atTop atTop :=
  ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp
    tendsto_natCast_atTop_atTop).const_mul_atTop hc

/-- A single constant and a single cutoff work for every aspect ratio. -/
theorem rectangle_three_eighths_bounds :
    ∃ c > (0 : ℝ), ∃ K : ℕ, ∀ {a b : ℕ}, K ≤ min a b →
      c * ((min a b : ℕ) : ℝ) ^ (3 / 8 : ℝ) ≤ (cStarRect a b : ℝ) ∧
      (rectangleDeficiency a b : ℝ) ≤ 18000 * ((min a b : ℕ) : ℝ) ^ (3 / 8 : ℝ) := by
  obtain ⟨c, hc, lower⟩ := rectangleDeficiency_three_eighths_lower
  obtain ⟨k, large⟩ := eventually_atTop.mp ((three_eighths_growth hc).eventually_ge_atTop 2)
  refine ⟨c / 2, by positivity, max (10000 ^ 8) k, ?_⟩
  intro a b h
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp h
  refine ⟨?_, rectangleDeficiency_three_eighths_upper h₁⟩
  have pos : 0 < min a b := lt_of_lt_of_le (by decide) h₁
  obtain ⟨ha, hb⟩ := lt_min_iff.mp pos
  have le := lower ha hb
  rw [rectangleDeficiency_eq_cStarRect_add_one ha hb, Nat.cast_add_one] at le
  linarith [large (min a b) h₂]

private theorem theta_of_between (f : ℕ → ℕ → ℕ)
    (lo : ∀ a b, cStarRect a b ≤ f a b) (hi : ∀ a b, f a b ≤ rectangleDeficiency a b) :
    (fun p : ℕ × ℕ => (f p.1 p.2 : ℝ)) =Θ[atTop]
      (fun p => ((min p.1 p.2 : ℕ) : ℝ) ^ (3 / 8 : ℝ)) := by
  obtain ⟨c, hc, K, bounds⟩ := rectangle_three_eighths_bounds
  constructor
  · apply IsBigO.of_bound 18000
    filter_upwards [eventually_ge_atTop (K, K)] with p hp
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact (Nat.cast_le.mpr (hi ..)).trans (bounds (le_min hp.1 hp.2)).2
  · refine isBigO_iff''.mpr ⟨c, hc, ?_⟩
    filter_upwards [eventually_ge_atTop (K, K)] with p hp
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact (bounds (le_min hp.1 hp.2)).1.trans (Nat.cast_le.mpr (lo ..))

theorem rectangleDeficiency_three_eighths_theta :
    (fun p : ℕ × ℕ => (rectangleDeficiency p.1 p.2 : ℝ)) =Θ[atTop]
      (fun p => ((min p.1 p.2 : ℕ) : ℝ) ^ (3 / 8 : ℝ)) :=
  theta_of_between rectangleDeficiency (fun _ _ => Nat.sub_le _ _) (fun _ _ => le_rfl)

theorem cStarRect_three_eighths_theta :
    (fun p : ℕ × ℕ => (cStarRect p.1 p.2 : ℝ)) =Θ[atTop]
      (fun p => ((min p.1 p.2 : ℕ) : ℝ) ^ (3 / 8 : ℝ)) :=
  theta_of_between cStarRect (fun _ _ => le_rfl) (fun _ _ => Nat.sub_le _ _)

/-- With fixed positive width, shortening that width gets arbitrarily expensive
as the height increases. -/
theorem tendsto_horizontalDeficiency {b : ℕ} (hb : 0 < b) :
    Tendsto (horizontalDeficiency b) atTop atTop := by
  obtain ⟨c, hc, lower⟩ := horizontalDeficiency_three_eighths_lower
  refine tendsto_atTop.mpr fun d => ?_
  filter_upwards [eventually_ge_atTop 1,
    (three_eighths_growth hc).eventually_ge_atTop (d : ℝ)] with a ha h
  exact Nat.cast_le.mp (h.trans (lower hb ha))

/-- At fixed height, the eventual cost is the least width cost over all
positive widths. Only the long direction can be shortened at that cost. -/
theorem rectangleDeficiency_stabilizes {b : ℕ} (hb : 0 < b) :
    ∃ d : ℕ, IsLeast {n | ∃ w : ℕ, 0 < w ∧ horizontalDeficiency w b = n} d ∧
      ∀ᶠ a : ℕ in atTop, rectangleDeficiency a b = d ∧
        horizontalDeficiency a b = d ∧ d < horizontalDeficiency b a := by
  let S := {n | ∃ w : ℕ, 0 < w ∧ horizontalDeficiency w b = n}
  have least : IsLeast S (sInf S) :=
    ⟨Nat.sInf_mem ⟨_, 1, one_pos, rfl⟩, fun _ h => Nat.sInf_le h⟩
  obtain ⟨w, hw, eq⟩ := least.1
  refine ⟨sInf S, least, ?_⟩
  filter_upwards [eventually_ge_atTop w,
    (tendsto_horizontalDeficiency hb).eventually (eventually_gt_atTop (sInf S))] with a ha h
  have cost : horizontalDeficiency a b = sInf S :=
    le_antisymm ((horizontalDeficiency_antitone hw ha b).trans_eq eq)
      (least.2 ⟨a, hw.trans_le ha, rfl⟩)
  exact ⟨by rw [rectangleDeficiency, cost, min_eq_left h.le], cost, h⟩

theorem cStarRect_stabilizes {b : ℕ} (hb : 0 < b) :
    ∃ c : ℕ, ∀ᶠ a : ℕ in atTop, cStarRect a b = c := by
  obtain ⟨d, _, h⟩ := rectangleDeficiency_stabilizes hb
  refine ⟨d - 1, ?_⟩
  filter_upwards [h] with a ha
  rw [cStarRect, ha.1]

end SquarePacking.Deficiency
