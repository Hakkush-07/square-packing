module

public import SquarePacking.Finite.FineGrid.Certificate
public import SquarePacking.Finite.FineGrid.Shift

/-! # Integrals of sliding windows on the fine mesh

Between two consecutive mesh positions, the integral over a window is the linear
interpolation of the two aligned integrals. This holds up to the ends of the board.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SquarePacking.Finite.FineGrid

private theorem cell_integral (w : ℕ → ℕ → ℕ) {n i : ℕ} (hi : i < n) {a b : ℝ}
    (ha : (i : ℝ) / 16 ≤ a) (hb : b ≤ (i + 1 : ℝ) / 16) (hab : a ≤ b) :
    ∫⁻ z in Ioc a b, wallProfile w (n / 16) z =
      ENNReal.ofReal ((b - a) * (w i (n - 1 - i) / (scale : ℝ))) := by
  have cell (z : ℝ) (hz : z ∈ Ioo a b) : wallProfile w (n / 16) z =
      ENNReal.ofReal (w i (n - 1 - i) / (scale : ℝ)) := by
    obtain ⟨hB, hl, hr⟩ := cell_indices hi ⟨ha.trans_lt hz.1, hz.2.trans_le hb⟩
    rw [wallProfile, indicator_of_mem hB, hl, hr]
  rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm, setLIntegral_congr_fun measurableSet_Ioo cell,
    lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, mul_comm,
    ENNReal.ofReal_mul (sub_nonneg.mpr hab)]

private theorem split_integral (f : ℝ → ℝ≥0∞) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∫⁻ z in Ioc a c, f z = (∫⁻ z in Ioc a b, f z) + ∫⁻ z in Ioc b c, f z := by
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc,
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]

private theorem shifted_cell (w : ℕ → ℕ → ℕ) {n i : ℕ} (hi : i + 1 < n) {d : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1 / 16) :
    ∫⁻ z in Ioc (i / 16 + d) (((i + 1 : ℕ) : ℝ) / 16 + d), wallProfile w (n / 16) z =
      ENNReal.ofReal (((1 / 16 - d) * w i (n - 1 - i) + d * w (i + 1) (n - 1 - (i + 1))) /
        (scale : ℝ)) := by
  push_cast
  have lo : i / 16 + d ≤ (i + 1 : ℝ) / 16 := by linarith
  have high : (i + 1 : ℝ) / 16 ≤ (i + 1 : ℝ) / 16 + d := by linarith
  rw [split_integral _ lo high, cell_integral w (i := i) (by omega) (by linarith) le_rfl lo,
    cell_integral w hi (by push_cast; rfl) (by push_cast; linarith) high,
    ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr lo) (by positivity))
      (mul_nonneg (sub_nonneg.mpr high) (by positivity))]
  congr 1
  ring

/-- A window starting `d` past a grid point takes `1/16 - d` from each cell of
the first aligned run and `d` from each cell of the next one. -/
private theorem sliding_integral (w : ℕ → ℕ → ℕ) {n s : ℕ} {d : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1 / 16) (m : ℕ) (hm : s + m < n) :
    ∫⁻ z in Ioc (s / 16 + d) (((s + m : ℕ) : ℝ) / 16 + d), wallProfile w (n / 16) z =
      ENNReal.ofReal (((1 / 16 - d) * runWeight w n s m + d * runWeight w n (s + 1) m) /
        (scale : ℝ)) := by
  have hc : 0 ≤ 1 / 16 - d := sub_nonneg.mpr hd'
  induction m with
  | zero => simp [runWeight]
  | succ m ih =>
    rw [Nat.add_succ, split_integral _ (b := ((s + m : ℕ) : ℝ) / 16 + d)
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]) (by push_cast; linarith),
      ih (by omega), shifted_cell w (i := s + m) (by omega) hd hd',
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    simp only [runWeight, Finset.sum_range_succ, Nat.cast_add, show s + 1 + m = s + m + 1 by omega]
    ring

private theorem interior_window {w : ℕ → ℕ → ℕ} {n : ℕ} (hn : 24 ≤ n)
    (h : AlignedBound w n) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ n / 16 - 23 / 16) :
    ∫⁻ z in Icc a (a + 23 / 16), wallProfile w (n / 16) z ≤ ENNReal.ofReal envelopeBound := by
  let s := min ⌊16 * a⌋₊ (n - 24)
  have hs : s + 23 < n := by dsimp [s]; omega
  have hlast : ((n - 24 : ℕ) : ℝ) + 24 = n := by
    exact_mod_cast (show n - 24 + 24 = n by omega)
  let d := a - s / 16
  have hd : 0 ≤ d := by
    have lower : (s : ℝ) ≤ ⌊16 * a⌋₊ := by exact_mod_cast min_le_left _ _
    dsimp [d]
    linarith [Nat.floor_le (show 0 ≤ 16 * a by positivity)]
  have hd' : d ≤ 1 / 16 := by
    dsimp [d, s]
    rcases le_total ⌊16 * a⌋₊ (n - 24) with hlo | hhi
    · rw [min_eq_left hlo]
      linarith [Nat.lt_floor_add_one (16 * a)]
    · rw [min_eq_right hhi]
      linarith
  have integral := sliding_integral w hd hd' 23 hs
  rw [show s / 16 + d = a by dsimp [d]; ring,
    show (((s + 23 : ℕ) : ℝ) / 16 + d) = a + 23 / 16 by dsimp [d]; push_cast; ring] at integral
  rw [setLIntegral_congr Ioc_ae_eq_Icc.symm, integral]
  apply ENNReal.ofReal_le_ofReal
  have first : (runWeight w n s 23 : ℝ) ≤ windowUnits := by exact_mod_cast h ⟨s, by omega⟩
  have next : (runWeight w n (s + 1) 23 : ℝ) ≤ windowUnits := by exact_mod_cast h ⟨s+1, by omega⟩
  calc
    _ ≤ ((1 / 16 - d) * windowUnits + d * windowUnits) / (scale : ℝ) :=
      div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left first (sub_nonneg.mpr hd'))
        (mul_le_mul_of_nonneg_left next hd)) (by positivity)
    _ = windowUnits / (16 * (scale : ℝ)) := by ring
    _ = envelopeBound := by norm_num [windowUnits, scale, envelopeBound]

/-- Clipping a window start to the range where all 23 cells fit can only increase
the integral, since the profile vanishes beyond the board. -/
theorem windowBound_of_aligned {w : ℕ → ℕ → ℕ} {n : ℕ} (hn : 24 ≤ n) (h : AlignedBound w n) :
    WindowBound w (n / 16) := by
  intro a
  let last : ℝ := n / 16 - 23 / 16
  let c := max 0 (min a last)
  have last₀ : 0 ≤ last := by
    dsimp [last]
    linarith [show (24 : ℝ) ≤ n by exact_mod_cast hn]
  refine le_trans ?_ (interior_window hn h (a := c) (le_max_left ..)
    (max_le last₀ (min_le_right ..)))
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ Icc a (a + 23 / 16)
  · by_cases hB : z ∈ Icc (0 : ℝ) (n / 16)
    · have hc : z ∈ Icc c (c + 23 / 16) := by
        refine ⟨max_le hB.1 ((min_le_left ..).trans hz.1), ?_⟩
        have hc' : min a last ≤ c := le_max_right ..
        rcases le_total a last with ha | ha
        · rw [min_eq_left ha] at hc'
          linarith [hz.2]
        · rw [min_eq_right ha] at hc'
          dsimp [last] at hc'
          linarith [hB.2]
      simp only [indicator_of_mem hz, indicator_of_mem hc, le_refl]
    · simp [indicator_of_mem hz, wallProfile, hB]
  · simp [indicator_of_notMem hz]

/-- The tabulated fine density satisfies both signed clamp inequalities on every
half-integer square starting at side 16.5. -/
theorem wallGains {k : ℕ} (hk : 16 ≤ k) :
    WallGains (k + 1 / 2) (density (k + 1 / 2) (k + 1 / 2)) := by
  have width : (((16 * k + 8 : ℕ) : ℝ) / 16) = k + 1 / 2 := by push_cast; ring
  have hn : 24 ≤ 16 * k + 8 := by omega
  obtain ⟨hx, hy⟩ := windowCertificate.aligned hk
  apply wallGains_of_window_bounds (by linarith [show (16 : ℝ) ≤ k by exact_mod_cast hk])
  · simpa only [width] using windowBound_of_aligned hn hx
  · simpa only [width] using windowBound_of_aligned hn hy

end SquarePacking.Finite.FineGrid
