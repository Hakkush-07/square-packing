module

public import SquarePacking.Covering.Lines

/-! # Line certificates for savings

The same spacing works for a nearly integral projected side and for a
sufficiently small tilt. Both criteria allow atoms on tile boundaries.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped NNReal

namespace SquarePacking.Covering

variable {k m d : ℕ} {Θ : Set Real.Angle}

private theorem grid_lower (hk : 0 < k) (hm : 0 < m) {q : UnitSquare}
    (fit : q.closedTile ⊆ board k) {e : ℝ} (he : 0 ≤ e)
    (matchSide : ∃ z : ℤ, |m * cosine (orientation q.angle) - z| ≤
      m * cosine (orientation q.angle) * sine (orientation q.angle) * e) :
    (m : ℝ) - e ≤ (grid k m).real q.closedTile := by
  let θ := orientation q.angle
  have hc : 0 < cosine θ := by linarith [(cosine_bounds θ).1]
  have hsin : |Real.sin q.canonical.angle| = sine θ := rfl
  have hcos : Real.cos q.canonical.angle = cosine θ := rfl
  have sub : q.canonical.closedTile ⊆ board k := by simpa using fit
  rw [← q.closedTile_canonical]
  rcases (show 0 ≤ sine θ from abs_nonneg _).eq_or_lt with zero | hs
  · have one : cosine θ = 1 := by
      have circle := unit_circle θ
      rw [← zero] at circle
      nlinarith
    exact (sub_le_self _ he).trans
      (grid_upright hm sub (hcos.trans one) (abs_eq_zero.mp (hsin.trans zero.symm)))
  obtain ⟨z, hz⟩ := matchSide
  have le := (abs_le.mp ((grid_tilted hk hm sub hc hs hcos hsin z).trans hz)).1
  apply le_of_mul_le_mul_left _ (show 0 < m * cosine θ * sine θ by positivity)
  linarith only [le]

private theorem rescale (hk : 0 < k) (hm : 0 < m) {t : ℝ} (ht : 0 < t)
    (h : ∀ q ∈ tests k Θ, t ≤ (grid k m).real q.closedTile) :
    budget k Θ ≤ (k * (m : ℝ) - 1) * k / t := by
  let w := (t⁻¹).toNNReal
  have hw : (w : ℝ) = t⁻¹ := Real.coe_toNNReal _ (by positivity)
  have cov : Covers k Θ (w • grid k m) := by
    intro q hq
    rw [measureReal_nnreal_smul_apply, hw, le_inv_mul_iff₀ ht, mul_one]
    exact h q hq
  refine (budget_le cov).trans ?_
  rw [measureReal_nnreal_smul_apply, hw, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left
    ((measureReal_mono (subset_univ _)).trans (grid_total hk hm).le) (by positivity)

/-- A common cosine denominator gives a linear saving on every integer board. -/
theorem common_denominator (hk : 0 < k) (hm : 0 < m)
    (h : ∀ θ ∈ Θ, ∃ z : ℤ, m * cosine θ = z) :
    (k : ℝ) / m ≤ saving k Θ := by
  have pos : (0 : ℝ) < m := by exact_mod_cast hm
  have le : budget k Θ ≤ (k * (m : ℝ) - 1) * k / m := by
    apply rescale hk hm pos
    intro q hq
    obtain ⟨z, hz⟩ := h _ hq.2
    simpa using grid_lower hk hm hq.1 le_rfl (e := 0) ⟨z, by simp [hz]⟩
  unfold saving
  rw [le_sub_comm]
  exact le.trans (by field_simp; linarith)

/-- Either the cosine projection is close to a grid multiple, or the tilt
is small enough to compare directly with an upright square. -/
def Matches (d m : ℕ) (θ : Real.Angle) : Prop :=
  (∃ z : ℤ, 8 * (d : ℝ) * |m * cosine θ - z| ≤ sine θ) ∨
    4 * (d : ℝ) * m * sine θ ≤ 1

theorem matches_zero (d m : ℕ) : Matches d m 0 := by
  right
  simp [sine]

private theorem small_tilt (θ : Real.Angle) :
    1 - cosine θ ≤ cosine θ * sine θ ^ 2 := by
  obtain ⟨_, le, hc⟩ := cosine_bounds θ
  nlinarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr le),
    congrArg (fun x => cosine θ * x) (unit_circle θ)]

/-- Pointwise error after putting density 1/m on each line. Taking z nearest
to the scaled cosine gives the distance-to-integers estimate. -/
theorem grid_discrepancy (hk : 0 < k) (hm : 0 < m) {q : UnitSquare}
    (fit : q.closedTile ⊆ board k) (hs : 0 < sine (orientation q.angle)) (z : ℤ) :
    let θ := orientation q.angle
    |(grid k m).real q.closedTile / m - 1| ≤
      min (|m * cosine θ - z| / ((m : ℝ) ^ 2 * cosine θ * sine θ)) (sine θ / m) := by
  intro θ
  have hc : 0 < cosine θ := by linarith [(cosine_bounds θ).1]
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  change 0 < sine θ at hs
  have sub : q.canonical.closedTile ⊆ board k := by simpa using fit
  have err (j : ℤ) := grid_tilted hk hm sub hc hs rfl rfl j
  have bound (j : ℤ) : |(grid k m).real q.closedTile / m - 1| ≤
      |m * cosine θ - j| / ((m : ℝ) ^ 2 * cosine θ * sine θ) := by
    rw [le_div_iff₀ (by positivity), ← q.closedTile_canonical]
    convert err j using 1
    rw [← abs_of_pos (show 0 < (m : ℝ) ^ 2 * cosine θ * sine θ by positivity), ← abs_mul]
    congr 1
    field_simp
  refine le_min (bound z) ((bound m).trans ?_)
  have le := (cosine_bounds θ).2.1
  rw [Int.cast_natCast, abs_of_nonpos (by nlinarith)]
  field_simp
  linarith only [small_tilt θ]

private theorem error_bound (hd : 0 < d) (hm : 0 < m) {θ : Real.Angle}
    (h : Matches d m θ) :
    ∃ z : ℤ, |m * cosine θ - z| ≤ m * cosine θ * sine θ * (1 / (4 * (d : ℝ) * m)) := by
  obtain ⟨half, le, _⟩ := cosine_bounds θ
  have hs : 0 ≤ sine θ := abs_nonneg _
  have dp : (0 : ℝ) < d := by exact_mod_cast hd
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  have cancel : m * cosine θ * sine θ * (1 / (4 * (d : ℝ) * m)) =
      cosine θ * sine θ / (4 * d) := by field_simp
  rw [cancel]
  rcases h with ⟨z, hz⟩ | small
  · refine ⟨z, (le_div_iff₀ (by positivity)).mpr ?_⟩
    linarith only [hz, mul_le_mul_of_nonneg_right half hs]
  refine ⟨m, ?_⟩
  rw [Int.cast_natCast, abs_of_nonpos (by nlinarith), le_div_iff₀ (by positivity)]
  have near := small_tilt θ
  have pos : 0 ≤ cosine θ := by linarith
  linarith only [mul_le_mul_of_nonneg_left near (show 0 ≤ 4 * (d : ℝ) * m by positivity),
    mul_le_mul_of_nonneg_left small (mul_nonneg pos hs)]

/-- The exact saving of the rescaled grid is a lower bound for the optimum. -/
theorem line_saving (hd : 0 < d) (hm : 0 < m) (h : ∀ θ ∈ Θ, Matches d m θ) :
    (d : ℝ) / (1 - 1 / (4 * (d : ℝ) * m ^ 2)) ≤ saving (↑(2 * d * m : ℕ)) Θ := by
  let k := 2 * d * m
  let t := (m : ℝ) - 1 / (4 * (d : ℝ) * m)
  have hk : 0 < k := by unfold k; positivity
  have dp : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have mp : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ht : 0 < t := by
    unfold t
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    nlinarith [show 1 ≤ (d : ℝ) * m from one_le_mul_of_one_le_of_one_le dp mp]
  have cost : budget k Θ ≤ (k * (m : ℝ) - 1) * k / t := by
    apply rescale hk hm ht
    intro q hq
    exact grid_lower hk hm hq.1 (by positivity) (error_bound hd hm (h _ hq.2))
  have eq : (d : ℝ) / (1 - 1 / (4 * (d : ℝ) * m ^ 2)) = d * (m : ℝ) / t := by
    rw [show 1 - 1 / (4 * (d : ℝ) * m ^ 2) = t / m by unfold t; field_simp,
      div_div_eq_mul_div]
  rw [eq, saving, le_sub_comm]
  refine cost.trans (le_of_eq ?_)
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff ht.ne']
  unfold t k
  push_cast
  field_simp
  ring

/-- A single grid covers every center at every listed angle. -/
theorem line_certificate (hd : 0 < d) (hm : 0 < m) (h : ∀ θ ∈ Θ, Matches d m θ) :
    (d : ℝ) < saving (↑(2 * d * m : ℕ)) Θ := by
  have dp : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have mp : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have big : 1 < 4 * (d : ℝ) * m ^ 2 := by
    nlinarith [show 1 ≤ (d : ℝ) * m ^ 2 from one_le_mul_of_one_le_of_one_le dp (by nlinarith)]
  refine lt_of_lt_of_le ?_ (line_saving hd hm h)
  exact lt_div_iff₀ (sub_pos.mpr ((div_lt_one (by positivity)).mpr big)) |>.mpr
    (mul_lt_of_lt_one_right (by positivity) (sub_lt_self _ (by positivity)))

/-- Vertical integer lines alone suffice for all tilts of sine at most ε.
This bound also applies to infinite orientation sets. -/
theorem integer_lines (hk : 0 < k) {ε : ℝ} (hε : 0 ≤ ε) (cap : ε < 1)
    (allowed : ∀ θ ∈ Θ, sine θ ≤ ε) :
    k * (1 - ε * k) / (1 - ε) ≤ saving k Θ := by
  have pos := sub_pos.mpr cap
  have le : budget k Θ ≤ (k * ((1 : ℕ) : ℝ) - 1) * k / (1 - ε) := by
    apply rescale hk (show 0 < 1 by decide) pos
    intro q hq
    let θ := orientation q.angle
    have hc := cosine_bounds θ
    have nn : 0 ≤ sine θ := abs_nonneg _
    have bound : |(1 : ℝ) * cosine θ - 1| ≤ 1 * cosine θ * sine θ * ε := by
      rw [one_mul, abs_of_nonpos (sub_nonpos.mpr hc.2.1)]
      have mul := mul_le_mul_of_nonneg_left (allowed θ hq.2)
        (mul_nonneg (show 0 ≤ cosine θ by linarith [hc.1]) nn)
      linarith only [mul, small_tilt θ]
    simpa only [Nat.cast_one] using
      (grid_lower hk (show 0 < 1 by decide) hq.1 hε ⟨1, by simpa using bound⟩)
  unfold saving
  rw [le_sub_comm]
  push_cast at le
  exact le.trans (by field_simp; linarith)

end SquarePacking.Covering
