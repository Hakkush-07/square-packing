module

public import SquarePacking.Deficiency.Rectangle.Lower
public import SquarePacking.Deficiency.Rectangle.Upper
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! # Decreasing one side of a square

The band supplies the upper estimate. The lower estimate uses just
the two horizontal walls. The limits also distinguish the two directions
of a rectangle whose aspect ratio stays away from one.
-/

public section

open Filter Topology Asymptotics

namespace SquarePacking.Deficiency.Rectangle

theorem diagonal_limit (band : HosonoBand) :
    Tendsto (fun k : ℕ => (horizontalDeficiency k k : ℝ) / (k : ℝ) ^ (3 / 8 : ℝ))
      atTop (𝓝 kappa) :=
  tendsto_of_le_liminf_of_limsup_le diagonal_liminf (diagonal_limsup band) diagonal_bdd
    (isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun _ => by positivity))

theorem diagonal_cStar_limit (band : HosonoBand) :
    Tendsto (fun k : ℕ => (cStarRect k k : ℝ) / (k : ℝ) ^ (3 / 8 : ℝ))
      atTop (𝓝 kappa) := by
  have one : Tendsto (fun k : ℕ => 1 / (k : ℝ) ^ (3 / 8 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Band.power_growth (by norm_num))
  have lim := (diagonal_limit band).sub one
  rw [sub_zero] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [← rectangleDeficiency_self, rectangleDeficiency_eq_cStarRect_add_one hk hk,
    Nat.cast_add_one, add_div, add_sub_cancel_right]

private theorem equivalent_of_limit {f : ℕ → ℕ}
    (lim : Tendsto (fun k : ℕ => (f k : ℝ) / (k : ℝ) ^ (3 / 8 : ℝ)) atTop (𝓝 kappa)) :
    (fun k => (f k : ℝ)) ~[atTop] (fun k => kappa * (k : ℝ) ^ (3 / 8 : ℝ)) := by
  apply (isEquivalent_iff_tendsto_one ?_).mpr
  · have h := lim.div_const kappa
    rw [div_self kappa_pos.ne'] at h
    simpa only [Pi.div_def, div_div, mul_comm kappa] using h
  · filter_upwards [eventually_gt_atTop 0] with k hk
    exact mul_ne_zero kappa_pos.ne' (by positivity)

theorem diagonal_asymptotic (band : HosonoBand) :
    (fun k : ℕ => (horizontalDeficiency k k : ℝ)) ~[atTop]
      (fun k => kappa * (k : ℝ) ^ (3 / 8 : ℝ)) :=
  equivalent_of_limit (diagonal_limit band)

theorem diagonal_cStar_asymptotic (band : HosonoBand) :
    (fun k : ℕ => (cStarRect k k : ℝ)) ~[atTop]
      (fun k => kappa * (k : ℝ) ^ (3 / 8 : ℝ)) :=
  equivalent_of_limit (diagonal_cStar_limit band)

/-- Uniformly for a ≥ (1 + δ)b, decreasing the width costs strictly less
than decreasing the height, once b is large enough in terms of δ. -/
theorem longer_side_cheaper (band : HosonoBand) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ b : ℕ in atTop, ∀ a : ℕ, (1 + δ) * b ≤ (a : ℝ) →
      horizontalDeficiency a b < horizontalDeficiency b a := by
  have gap := Real.one_lt_rpow (lt_add_of_pos_right 1 hδ) (by norm_num : (0 : ℝ) < 3 / 8)
  have pos := zero_lt_one.trans gap
  obtain ⟨c, lo, hi⟩ := exists_between (div_lt_self kappa_pos gap)
  have pc := (div_pos kappa_pos pos).trans lo
  obtain ⟨N, lower⟩ := eventually_atTop.mp (narrow_lower hi)
  have upper := (diagonal_limit band).eventually (gt_mem_nhds ((div_lt_iff₀ pos).mp lo))
  filter_upwards [upper, eventually_ge_atTop N, eventually_gt_atTop 0] with b cost large hb
  intro a wide
  have le : b ≤ a := Nat.cast_le.mp
    ((le_mul_of_one_le_left (Nat.cast_nonneg b) (le_add_of_nonneg_right hδ.le)).trans wide)
  apply (Nat.cast_lt (α := ℝ)).mp
  calc
    (horizontalDeficiency a b : ℝ) ≤ horizontalDeficiency b b :=
      Nat.cast_le.mpr (horizontalDeficiency_le_diagonal hb le)
    _ < c * (1 + δ) ^ (3 / 8 : ℝ) * (b : ℝ) ^ (3 / 8 : ℝ) :=
      (div_lt_iff₀ (by positivity)).mp cost
    _ = c * ((1 + δ) * b) ^ (3 / 8 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg b), mul_assoc]
    _ ≤ c * (a : ℝ) ^ (3 / 8 : ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) wide (by norm_num)) pc.le
    _ < horizontalDeficiency b a := lower a (large.trans le) b hb le

/-- At the first successful deletion count a shorter width is attainable,
and every packing with width at most a still needs the full height b. -/
theorem longer_side_first (band : HosonoBand) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ b : ℕ in atTop, ∀ a : ℕ, (1 + δ) * b ≤ (a : ℝ) →
      let d := rectangleDeficiency a b
      d = horizontalDeficiency a b ∧
      (∃ x : ℝ, 0 < x ∧ x < a ∧ Nonempty (Packing (Fin (a * b - d)) x b)) ∧
      ∀ {x y : ℝ}, Packing (Fin (a * b - d)) x y → x ≤ a → (b : ℝ) ≤ y := by
  filter_upwards [longer_side_cheaper band hδ, eventually_gt_atTop 0] with b cost hb
  intro a wide d
  have ha : 0 < a := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) wide)
  have cheaper := cost a wide
  have eq : d = horizontalDeficiency a b := min_eq_left cheaper.le
  refine ⟨eq, (horizontalDeficiency_le_iff ha).mp eq.ge, ?_⟩
  intro x y P hx
  by_contra! hy
  have bound := P.swapAxes.card_le_compressedPackingNumber hb hy hx
  rw [Fintype.card_fin] at bound
  apply cheaper.not_ge
  rw [← eq, horizontalDeficiency, Nat.mul_comm b a, tsub_le_iff_tsub_le]
  exact bound

end SquarePacking.Deficiency.Rectangle
