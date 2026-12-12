module

public import SquarePacking.Piercing.Density.Bounds
public import SquarePacking.Piercing.Density.Fractional
public import SquarePacking.Piercing.Line

/-! # Asymptotic piercing density

The finite estimates imply the common real-side limit. Projecting marks
in the slabs of an integer box then shows monotonicity in the dimension.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing

open HypercubePacking Filter Topology

private theorem tendsto_ratio (d : ℕ) (f : ℝ → ℕ)
    (lo : ∀ L, closedNumber d L ≤ f L) (hi : ∀ L, f L ≤ interiorNumber d L) :
    Tendsto (fun L : ℝ => (f L : ℝ) / L ^ d) atTop (𝓝 (density d)) := by
  have lim : Tendsto (fun L : ℝ => density d * (1 - Real.sqrt d / L) ^ d)
      atTop (𝓝 (density d)) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_id.const_div_atTop (Real.sqrt d))).pow d).const_mul (density d)
  refine lim.squeeze' tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_ge_atTop (Real.sqrt d)] with L h ht
    have hp := zero_lt_one.trans h
    have hb := density_le_closedNumber d h.le
    rw [max_eq_left (sub_nonneg.mpr ht)] at hb
    rw [show 1 - Real.sqrt d / L = (L - Real.sqrt d) / L by rw [sub_div, div_self hp.ne'],
      div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hb.trans (Nat.cast_le.mpr (lo L))) (by positivity)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with L h
    exact (div_le_iff₀ (pow_pos (zero_lt_one.trans h) d)).mpr
      ((Nat.cast_le.mpr (hi L)).trans (interiorNumber_le_density d h.le))

theorem tendsto_closed_density (d : ℕ) :
    Tendsto (fun L : ℝ => (closedNumber d L : ℝ) / L ^ d) atTop (𝓝 (density d)) :=
  tendsto_ratio d _ (fun _ => le_rfl) (closedNumber_le_interiorNumber d)

theorem tendsto_interior_density (d : ℕ) :
    Tendsto (fun L : ℝ => (interiorNumber d L : ℝ) / L ^ d) atTop (𝓝 (density d)) :=
  tendsto_ratio d _ (closedNumber_le_interiorNumber d) (fun _ => le_rfl)

/-- The asymptotic cost of requiring unit point masses instead of general measures. -/
theorem tendsto_closed_div_fractional (d : ℕ) :
    Tendsto (fun L : ℝ => (closedNumber d L : ℝ) / (fractionalNumber d L).toReal)
      atTop (𝓝 (density d)) := by
  have h := (tendsto_closed_density d).div (tendsto_fractional_density d) one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact div_div_div_cancel_right₀ (pow_ne_zero d hL.ne') _ _

private theorem integral_sides (d : ℕ) :
    Tendsto (fun n : ℕ => (interiorNumber d n : ℝ) / (n : ℝ) ^ d) atTop (𝓝 (density d)) :=
  (tendsto_interior_density d).comp tendsto_natCast_atTop_atTop

theorem density_one : density 1 = 1 := by
  have h : Tendsto (fun n : ℕ => (interiorNumber 1 n : ℝ) / (n : ℝ) ^ 1) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hp : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [interiorNumber_one_dim hp, Nat.floor_natCast, pow_one,
      div_self (zero_lt_one.trans_le hp).ne']
  exact tendsto_nhds_unique (integral_sides 1) h

theorem density_mono : Monotone density := by
  apply monotone_nat_of_le_succ
  intro d
  apply le_of_tendsto_of_tendsto (integral_sides d) (integral_sides (d + 1))
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨_, ⟨P⟩⟩ := integer_mem_feasibleSides (d := 1) (n := n) (k := n) (by simp)
  have h := mul_interiorNumber_le P d
  rw [Nat.add_comm] at h
  have h' : (n : ℝ) * interiorNumber d n ≤ interiorNumber (d + 1) n := by exact_mod_cast h
  rw [pow_succ', ← mul_div_mul_left _ _ hp.ne']
  exact div_le_div_of_nonneg_right h' (by positivity)

end SquarePacking.Piercing
