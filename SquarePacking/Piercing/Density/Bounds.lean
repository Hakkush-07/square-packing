module

public import SquarePacking.Piercing.Density.Boxes
public import SquarePacking.Piercing.Density.Disjoint
public import SquarePacking.Piercing.Transfer
import Mathlib.Tactic.Ring

/-! # Finite bounds for piercing density

Compare disjoint small boxes with overlapping larger boxes in the same
container. Letting their counts grow removes the rounding error. This
argument uses only finite boxes, independently of periodic averaging.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing

open Filter Topology

def ratios (d : ℕ) : Set ℝ :=
  (fun L : ℝ => (closedNumber d L : ℝ) / L ^ d) '' Set.Ici 1

/-- The supremum of finite closed piercing densities. -/
def density (d : ℕ) : ℝ := sSup (ratios d)

private theorem nonempty_ratios (d : ℕ) : (ratios d).Nonempty :=
  ⟨_, 1, le_rfl, rfl⟩

theorem ratio_le_of_boxes (d : ℕ) {a b : ℝ} (ha : 0 < a) (hb : Real.sqrt d < b) :
    (closedNumber d a : ℝ) / a ^ d ≤ (closedNumber d b : ℝ) / (b - Real.sqrt d) ^ d := by
  let t := b - Real.sqrt d
  have ht : 0 < t := sub_pos.mpr hb
  have bound (n : ℕ) :
      (closedNumber d a : ℝ) ≤ (a / t + 1 / (n + 1 : ℝ)) ^ d * closedNumber d b := by
    let m := ⌊(n + 1 : ℝ) * a / t⌋₊ + 1
    have large : ((n + 1 : ℕ) : ℝ) * a < (m : ℝ) * t := by
      rw [← div_lt_iff₀ ht]
      simpa [m] using Nat.lt_floor_add_one ((n + 1 : ℝ) * a / t)
    have small : (m : ℝ) ≤ (n + 1 : ℝ) * (a / t + 1 / (n + 1 : ℝ)) := by
      rw [mul_add, mul_one_div_cancel (by positivity : (n + 1 : ℝ) ≠ 0), ← mul_div_assoc]
      simpa [m] using add_le_add_left
        (Nat.floor_le (by positivity : 0 ≤ (n + 1 : ℝ) * a / t)) 1
    have h := (boxes_le_closedNumber d ha large).trans
      (closedNumber_le_boxes d hb (m := m) (Nat.succ_pos _) le_rfl)
    apply le_of_mul_le_mul_left _ (pow_pos (by positivity : (0 : ℝ) < n + 1) d)
    calc
      _ ≤ (m : ℝ) ^ d * closedNumber d b := by exact_mod_cast h
      _ ≤ ((n + 1 : ℝ) * (a / t + 1 / (n + 1 : ℝ))) ^ d * closedNumber d b :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) small d) (by positivity)
      _ = _ := by rw [mul_pow, mul_assoc]
  have lim : Tendsto (fun n : ℕ => (a / t + 1 / (n + 1 : ℝ)) ^ d * closedNumber d b)
      atTop (𝓝 ((a / t) ^ d * closedNumber d b)) := by
    simpa using (((tendsto_const_nhds (x := a / t)).add
      tendsto_one_div_add_atTop_nhds_zero_nat).pow d).mul_const (closedNumber d b : ℝ)
  apply (div_le_iff₀ (pow_pos ha d)).mpr
  refine (ge_of_tendsto lim (Eventually.of_forall bound)).trans_eq ?_
  change (a / t) ^ d * _ = _ / t ^ d * _
  rw [div_pow]
  ring

theorem density_le_of_forall (d : ℕ) {r : ℝ}
    (h : ∀ a : ℝ, 1 ≤ a → (closedNumber d a : ℝ) / a ^ d ≤ r) : density d ≤ r := by
  apply csSup_le (nonempty_ratios d)
  rintro _ ⟨a, ha, rfl⟩
  exact h a ha

theorem density_le_ratio (d : ℕ) {L : ℝ} (h : Real.sqrt d < L) :
    density d ≤ (closedNumber d L : ℝ) / (L - Real.sqrt d) ^ d :=
  density_le_of_forall d fun _ ha => ratio_le_of_boxes d (zero_lt_one.trans_le ha) h

theorem ratio_le_density (d : ℕ) {L : ℝ} (h : 1 ≤ L) :
    (closedNumber d L : ℝ) / L ^ d ≤ density d := by
  have hb : BddAbove (ratios d) := by
    have ht : Real.sqrt d < Real.sqrt d + 1 := lt_add_one _
    refine ⟨(closedNumber d (Real.sqrt d + 1) : ℝ) / (Real.sqrt d + 1 - Real.sqrt d) ^ d, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact ratio_le_of_boxes d (zero_lt_one.trans_le ha) ht
  exact le_csSup hb ⟨L, h, rfl⟩

theorem density_nonneg (d : ℕ) : 0 ≤ density d :=
  (by positivity : (0 : ℝ) ≤ (closedNumber d 1 : ℝ) / 1 ^ d).trans (ratio_le_density d le_rfl)

/-- Only one layer of width √d is lost in passing to finite sides. -/
theorem density_le_closedNumber (d : ℕ) {L : ℝ} (h : 1 ≤ L) :
    density d * (max (L - Real.sqrt d) 0) ^ d ≤ closedNumber d L := by
  rcases lt_or_ge (Real.sqrt d) L with hL | hL
  · rw [max_eq_left (sub_nonneg.mpr hL.le)]
    exact (le_div_iff₀ (pow_pos (sub_pos.mpr hL) d)).mp (density_le_ratio d hL)
  · have hd : d ≠ 0 := by
      rintro rfl
      norm_num at hL
      linarith
    simp [max_eq_right (sub_nonpos.mpr hL), zero_pow hd]

theorem interiorNumber_le_density (d : ℕ) {L : ℝ} (h : 1 ≤ L) :
    (interiorNumber d L : ℝ) ≤ density d * L ^ d := by
  have lim : Tendsto (fun x : ℝ => density d * x ^ d) (𝓝[>] L) (𝓝 (density d * L ^ d)) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).pow d).const_mul _
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hL := zero_lt_one.trans_le h
  have hlt : L < x := hx
  exact (Nat.cast_le.mpr (interiorNumber_le_closedNumber d hL.le hlt)).trans
    ((div_le_iff₀ (pow_pos (hL.trans hlt) d)).mp (ratio_le_density d (h.trans hlt.le)))

theorem density_bounds (d : ℕ) {L : ℝ} (h : 1 ≤ L) :
    density d * (max (L - Real.sqrt d) 0) ^ d ≤ closedNumber d L ∧
    closedNumber d L ≤ interiorNumber d L ∧ interiorNumber d L ≤ ⌊density d * L ^ d⌋₊ :=
  ⟨density_le_closedNumber d h, closedNumber_le_interiorNumber d L,
    Nat.le_floor (interiorNumber_le_density d h)⟩

end SquarePacking.Piercing
