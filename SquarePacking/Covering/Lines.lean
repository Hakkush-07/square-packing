module

public import SquarePacking.Covering.Sections

/-! # Interior vertical lines

Use unscaled length on the lines first. The tilted estimate is two-sided.
For an upright square we count at least m complete chords, including edges.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace SquarePacking.Covering

variable {k m : ℕ}

def abscissa (m i : ℕ) : ℝ := ((i : ℝ) + 1) / m

def line (k m i : ℕ) : Measure Point :=
  (volume.restrict (Ioo (0 : ℝ) k)).map fun y => (abscissa m i, y)

instance (i : ℕ) : IsFiniteMeasure (line k m i) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) k)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; finiteness⟩
  unfold line
  infer_instance

def grid (k m : ℕ) : Measure Point :=
  ∑ i ∈ Finset.range (k * m - 1), line k m i

instance : IsFiniteMeasure (grid k m) := by unfold grid; infer_instance

private theorem grid_sum (k m : ℕ) (A : Set Point) :
    (grid k m).real A = ∑ i ∈ Finset.range (k * m - 1), (line k m i).real A := by
  simp only [measureReal_def, grid, sum_apply,
    ENNReal.toReal_sum (fun i _ => measure_ne_top (line k m i) A)]

private theorem push (k m i : ℕ) (A : Set Point) (meas : MeasurableSet A) :
    (line k m i).real A =
      (volume.restrict (Ioo (0 : ℝ) k)).real ((fun y => (abscissa m i, y)) ⁻¹' A) := by
  rw [line, measureReal_def, Measure.map_apply (by fun_prop) meas, measureReal_def]

theorem grid_total (hk : 0 < k) (hm : 0 < m) :
    (grid k m).real univ = (k * (m : ℝ) - 1) * k := by
  rw [grid_sum]
  have one (i : ℕ) : (line k m i).real univ = k := by
    rw [push _ _ _ _ MeasurableSet.univ, preimage_univ, measureReal_def,
      Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal
        (Nat.cast_nonneg _)]
  simp only [one, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_sub (Nat.mul_pos hk hm), Nat.cast_mul, Nat.cast_one]

private theorem grid_chords {q : UnitSquare} (fit : q.closedTile ⊆ board k) :
    (grid k m).real q.closedTile =
      ∑ i ∈ Finset.range (k * m - 1), chord q (abscissa m i) := by
  rw [grid_sum]
  apply Finset.sum_congr rfl
  intro i _
  have sub : (fun y => (abscissa m i, y)) ⁻¹' q.closedTile ⊆ Ioo (0 : ℝ) k :=
    fun _ hy => (fit hy).2
  rw [push _ _ _ _ q.isClosed_closedTile.measurableSet,
    measureReal_restrict_apply (q.isClosed_closedTile.measurableSet.preimage (by fun_prop)),
    inter_eq_self_of_subset_left sub]
  rfl

theorem grid_upright (hm : 0 < m) {q : UnitSquare} (fit : q.closedTile ⊆ board k)
    (hc : Real.cos q.angle = 1) (hs : Real.sin q.angle = 0) :
    (m : ℝ) ≤ (grid k m).real q.closedTile := by
  have pos : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨lo, hi⟩ := horizontal_endpoints fit hc (show |Real.sin q.angle| = 0 by simp [hs])
  let a := (m : ℝ) * (q.center.1 - 1 / 2)
  let h := ⌊a⌋₊
  have flo : (h : ℝ) ≤ a := Nat.floor_le (mul_nonneg pos.le (by linarith))
  have fhi : a < (h : ℝ) + 1 := Nat.lt_floor_add_one a
  have bound : h + m < k * m := by
    have : (h : ℝ) + m < k * (m : ℝ) := by
      unfold a at flo
      linarith only [flo, mul_lt_mul_of_pos_left hi pos]
    exact_mod_cast this
  have sub : Finset.Ico h (h + m) ⊆ Finset.range (k * m - 1) := by
    intro i hi
    rw [Finset.mem_range]
    have := (Finset.mem_Ico.mp hi).2
    omega
  rw [grid_chords fit]
  calc
    _ = ∑ _i ∈ Finset.Ico h (h + m), (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ Finset.Ico h (h + m), chord q (abscissa m i) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨l, u⟩ := Finset.mem_Ico.mp hi
      have l' : (h : ℝ) ≤ i := by exact_mod_cast l
      have u' : (i : ℝ) + 1 ≤ h + (m : ℝ) := by exact_mod_cast u
      have x : abscissa m i - q.center.1 ∈ Icc (-(1 / 2)) (1 / 2) := by
        rw [abscissa, mem_Icc, le_sub_iff_add_le, sub_le_iff_le_add,
          le_div_iff₀ pos, div_le_iff₀ pos]
        unfold a at flo fhi
        constructor <;> linarith
      have eq : slice q (abscissa m i) = Icc (q.center.2 - 1 / 2) (q.center.2 + 1 / 2) := by
        ext y
        change (abscissa m i, y) ∈ q.closedTile ↔ _
        simp only [UnitSquare.closedTile, mem_preimage, mem_prod, UnitSquare.coord,
          hc, hs, mul_one, mul_zero, add_zero, zero_add, x, true_and, mem_Icc]
        constructor <;> intro hy <;> constructor <;> linarith
      rw [chord, eq, Real.volume_real_Icc]
      exact le_max_of_le_left (by linarith)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => measureReal_nonneg

theorem grid_tilted (hk : 0 < k) (hm : 0 < m) {q : UnitSquare}
    (fit : q.closedTile ⊆ board k) {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hcos : Real.cos q.angle = c) (hsin : |Real.sin q.angle| = s) (z : ℤ) :
    |m * c * s * ((grid k m).real q.closedTile - m)| ≤ |m * c - z| := by
  have pos : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨lo, hi⟩ := horizontal_endpoints fit hcos hsin
  let t := (m : ℝ) * (q.center.1 + (c + s) / 2)
  have l : m * c + m * s ≤ t := by
    unfold t
    linarith only [mul_pos pos lo]
  have u : t ≤ ↑(k * m - 1 : ℕ) + (1 : ℝ) := by
    rw [Nat.cast_sub (Nat.mul_pos hk hm), Nat.cast_one, Nat.cast_mul]
    unfold t
    linarith only [mul_lt_mul_of_pos_left hi pos]
  rw [grid_chords fit, mul_sub, Finset.mul_sum, show m * c * s * m = m * c * (m * s) by ring]
  have e (i : ℕ) : m * c * s * chord q (abscissa m i) =
      tent (m * c) (m * s) (t - ((i : ℝ) + 1)) := by
    rw [chord_eq_tent q pos hc hs hcos hsin]
    congr 1
    unfold t abscissa
    field_simp
    ring
  simp_rw [e]
  exact tent_sum _ (by positivity) (by positivity) l u z

end SquarePacking.Covering
