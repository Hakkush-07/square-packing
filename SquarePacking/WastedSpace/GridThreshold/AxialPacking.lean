module

public import SquarePacking.WastedSpace.GridThreshold.AxialTest
public import SquarePacking.WastedSpace.GridThreshold.Energy
public import SquarePacking.WastedSpace.GridThreshold.Weight
import Mathlib.Algebra.Order.Round
import Mathlib.Topology.Algebra.Order.Floor

/-! # Counting simultaneous centre deviations in the axial test

Choose a continuous, piecewise linear test on the circle. Summing its signed
tile gains bounds the cutoff energy in terms of waste, discarded energy and
the number of small tiles far from grid centres in both coordinates.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.WastedSpace

/-- At least one coordinate of the centre agrees with a grid centre to within
one tenth of a unit, modulo the integer lattice. -/
def nearGridLine (q : UnitSquare) : Prop :=
  (∃ j : ℤ, |q.center.1 - 1 / 2 - j| ≤ 1 / 10) ∨
  (∃ j : ℤ, |q.center.2 - 1 / 2 - j| ≤ 1 / 10)

open Classical in
/-- The actual set counted by `M` in the manuscript, at inclination cutoff `t`. -/
def exceptionalTiles {ι : Type*} [Fintype ι] {a b : ℝ} (P : Packing ι a b) (t : ℝ) :
    Finset ι := Finset.univ.filter fun i => (P.tile i).inclination ≤ t ∧ ¬ nearGridLine (P.tile i)

private def trapezoid (t : ℝ) : ℝ := min 1 (max 0 ((min t (1 - t) - 3 / 25) * (25 / 2)))

/-- A concrete axial weight with a plateau on the central three fifths of
each period and a zero neighbourhood of every integer. -/
theorem exists_axial_profile :
    ∃ p : ℝ → ℝ, Continuous p ∧ Function.Periodic p 1 ∧
      (∀ t, 0 ≤ p t) ∧ (∀ t, p t ≤ 1) ∧
      (∀ (j : ℤ) (t : ℝ), |t - j| ≤ 3 / 25 → p t = 0) ∧
      3 / 5 ≤ ∫ t in (0 : ℝ)..1, p t := by
  let p := trapezoid ∘ Int.fract
  have hc : Continuous trapezoid := by unfold trapezoid; fun_prop
  have hp : Continuous p :=
    hc.continuousOn.comp_fract'' (by norm_num [trapezoid])
  have h₀ (t : ℝ) : 0 ≤ p t := le_min zero_le_one (le_max_left ..)
  refine ⟨p, hp, fun t => by simp [p, Int.fract_add_one], h₀, fun _ => min_le_left .., ?_, ?_⟩
  · intro j t ht
    have h := (round_le t j).trans ht
    rw [abs_sub_round_eq_min] at h
    dsimp [p, trapezoid]
    rw [max_eq_left (by linarith only [h]), min_eq_right zero_le_one]
  · have hon (t : ℝ) (ht : t ∈ Icc (1 / 5 : ℝ) (4 / 5)) : p t = 1 := by
      have hf : Int.fract t = t := Int.fract_eq_self.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hl : 1 / 5 ≤ min t (1 - t) := le_min ht.1 (by linarith [ht.2])
      dsimp [p, trapezoid]
      have hval : 1 ≤ (min t (1 - t) - 3 / 25) * (25 / 2) := by linarith only [hl]
      rw [hf, min_eq_left (hval.trans (le_max_right ..))]
    have hspan : (∫ t in (1 / 5 : ℝ)..(4 / 5), p t) = 3 / 5 := by
      have hab : (1 / 5 : ℝ) ≤ 4 / 5 := by norm_num
      rw [intervalIntegral.integral_congr (g := fun _ => 1)
        (fun t ht => hon _ (uIcc_of_le hab ▸ ht))]
      norm_num
    rw [← hspan]
    exact intervalIntegral.integral_mono_interval (by norm_num) (by norm_num)
      (by norm_num) (Filter.Eventually.of_forall h₀) (hp.intervalIntegrable ..)

/-- The partial outer strips have zero integral in the short direction. -/
theorem integral_axial_board (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 3 / 25)
    {p : ℝ → ℝ} (hp : Continuous p) (per : Function.Periodic p 1)
    (hz : ∀ (j : ℤ) (t : ℝ), |t - j| ≤ 3 / 25 → p t = 0) :
    (∫ z in rect (k + ε) (k + ε), p z.1 + p z.2) =
      2 * (k + ε) * ((k : ℝ) * ∫ t in (0 : ℝ)..1, p t) := by
  let a := (k : ℝ) + ε
  let μ := ∫ t in (0 : ℝ)..1, p t
  let I := Icc 0 a
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hin : ∫ t in I, p t = (k : ℝ) * μ := by
    have hstart : (∫ t in (0 : ℝ)..ε, p t) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0) (fun t ht => hz 0 t (by
        rw [uIcc_of_le hε] at ht
        simpa [abs_of_nonneg ht.1] using ht.2.trans hε'))]
      simp
    have h := per.intervalIntegral_add_zsmul_eq (k : ℤ) ε (hp.intervalIntegrable)
    simp only [zsmul_eq_mul, Int.cast_natCast, mul_one] at h
    rw [per.intervalIntegral_add_eq ε 0, zero_add] at h
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha,
      ← intervalIntegral.integral_add_adjacent_intervals (hp.intervalIntegrable _ ε)
        (hp.intervalIntegrable ε a), hstart, zero_add]
    simpa [a, μ, add_comm] using h
  have hi : IntegrableOn p I := hp.continuousOn.integrableOn_Icc
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) I := integrableOn_const measure_Icc_lt_top.ne
  have board : (∫ z in rect a a, p z.1 + p z.2) = 2 * a * ((k : ℝ) * μ) := by
    change (∫ z in I ×ˢ I, p z.1 + p z.2) = _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have eqv (z : Point) : p z.1 + p z.2 = p z.1 * 1 + 1 * p z.2 := by ring
    simp_rw [eqv]
    rw [integral_add (hi.mul_prod hconst) (hconst.mul_prod hi),
      integral_prod_mul p (fun _ : ℝ => 1), integral_prod_mul (fun _ : ℝ => 1) p, hin,
      setIntegral_const]
    simp [I, measureReal_def, Real.volume_Icc, ha]
    ring
  exact board

private theorem sum_axial_error_le {ι : Type*} [Fintype ι] {k : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (hε' : ε ≤ 3 / 25) (P : Packing ι (k + ε) (k + ε))
    {p : ℝ → ℝ} (hp : Continuous p) (per : Function.Periodic p 1)
    (h₀ : ∀ t, 0 ≤ p t) (h₁ : ∀ t, p t ≤ 1)
    (hz : ∀ (j : ℤ) (t : ℝ), |t - j| ≤ 3 / 25 → p t = 0) :
    ∑ i, ((∫ z in (P.tile i).closedTile, p z.1 + p z.2) - 2 * ∫ t in (0 : ℝ)..1, p t) ≤
      2 * P.waste := by
  let a := (k : ℝ) + ε
  let μ := ∫ t in (0 : ℝ)..1, p t
  let I := Icc 0 a
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hm : 0 ≤ μ := intervalIntegral.integral_nonneg zero_le_one fun t _ => h₀ t
  have hm' : μ ≤ 1 := by
    simpa [μ] using intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (hp.intervalIntegrable ..) intervalIntegrable_const (fun t _ => h₁ t)
  have board := integral_axial_board k hε hε' hp per hz
  have hcont : Continuous (fun z : Point => p z.1 + p z.2) := by fun_prop
  have bal := integral_uncovered_eq_sub_tiles P
    (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
  have hnon := integral_nonneg (μ := volume.restrict P.uncovered)
    (fun z : Point => add_nonneg (h₀ z.1) (h₀ z.2))
  change ∫ z in P.uncovered, p z.1 + p z.2 = (∫ z in rect a a, p z.1 + p z.2) - _ at bal
  dsimp only [a] at bal
  rw [board] at bal
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hw := P.waste_nonneg ha ha
  have e := mul_nonneg (sub_nonneg.mpr hm') hw
  have ea := mul_nonneg (mul_nonneg ha hε) hm
  dsimp [Packing.waste, a] at bal e ea ⊢
  dsimp [μ] at *
  nlinarith only [bal, hnon, e, ea]

/-- Packing-level axial estimate. Every retained small tile away from the
exceptional set contributes a definite multiple of its squared inclination.
The bound holds for every placement and every cutoff supported below `t`. -/
theorem cutoffEnergy_le_waste_add_exceptionalEnergy {ι : Type*} [Fintype ι] {k : ℕ} {ε t : ℝ}
    (P : Packing ι (k + ε) (k + ε)) (hε : 0 ≤ ε) (hε' : ε ≤ 3 / 25)
    (ht : t ≤ 1 / 100) (w : ι → ℝ)
    (hw₁ : ∀ i, w i ≤ 1) (hsupp : ∀ i, t < (P.tile i).inclination → w i = 0) :
    cutoffEnergy P w ≤ 40 * (P.waste + (P.angularEnergy - cutoffEnergy P w)) +
      41 * ∑ i ∈ exceptionalTiles P t, (P.tile i).inclination ^ 2 := by
  classical
  obtain ⟨p, hp, per, h₀, h₁, hz, hm⟩ := exists_axial_profile
  let e (i : ι) := (P.tile i).inclination ^ 2
  let mass (i : ι) := (∫ z in (P.tile i).closedTile, p z.1 + p z.2) -
    2 * ∫ t in (0 : ℝ)..1, p t
  have lower (i : ι) : -(2 * e i) ≤ mass i :=
    (abs_le.mp (GridTile.abs_axial_mass_sub_mean (P.tile i) hp per h₀ h₁)).1
  have perTile (i : ι) :
      w i * e i ≤ 20 * mass i + 40 * (e i - w i * e i) +
        (if i ∈ exceptionalTiles P t then 41 * e i else 0) := by
    by_cases hsmall : (P.tile i).inclination ≤ t
    · by_cases near : nearGridLine (P.tile i)
      · have h := GridTile.axial_mass_near_grid_line (P.tile i) hp per h₁ hz hm
          (hsmall.trans ht) near
        have out : i ∉ exceptionalTiles P t := by simp [exceptionalTiles, near]
        rw [ite_eq_right out]
        have hwt := mul_le_of_le_one_left (sq_nonneg (P.tile i).inclination) (hw₁ i)
        change e i / 20 ≤ mass i at h
        change w i * e i ≤ e i at hwt
        linarith
      · have inside : i ∈ exceptionalTiles P t := by simp [exceptionalTiles, hsmall, near]
        rw [ite_eq_left inside]
        have wt : w i * e i ≤ e i := mul_le_of_le_one_left (sq_nonneg _) (hw₁ i)
        linarith [lower i]
    · have out : i ∉ exceptionalTiles P t := by simp [exceptionalTiles, hsmall]
      rw [ite_eq_right out, hsupp i (lt_of_not_ge hsmall), zero_mul]
      linarith [lower i]
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => perTile i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] at sum
  have hb := sum_axial_error_le hε hε' P hp per h₀ h₁ hz
  change (∑ i, mass i) ≤ 2 * P.waste at hb
  change (∑ i, w i * e i) ≤ 40 * (P.waste + ((∑ i, e i) - (∑ i, w i * e i))) + _
  linarith only [hb, sum]

/-- Counting each exceptional tile at the cutoff gives the cardinality form. -/
theorem cutoffEnergy_le_waste_add_exceptional {ι : Type*} [Fintype ι] {k : ℕ} {ε t : ℝ}
    (P : Packing ι (k + ε) (k + ε)) (hε : 0 ≤ ε) (hε' : ε ≤ 3 / 25)
    (ht : t ≤ 1 / 100) (w : ι → ℝ)
    (hw₁ : ∀ i, w i ≤ 1) (hsupp : ∀ i, t < (P.tile i).inclination → w i = 0) :
    cutoffEnergy P w ≤ 40 * (P.waste + (P.angularEnergy - cutoffEnergy P w)) +
      41 * t ^ 2 * (exceptionalTiles P t).card := by
  classical
  have bound := cutoffEnergy_le_waste_add_exceptionalEnergy P hε hε' ht w hw₁ hsupp
  have en : ∑ i ∈ exceptionalTiles P t, (P.tile i).inclination ^ 2 ≤
      ∑ _i ∈ exceptionalTiles P t, t ^ 2 := by
    apply Finset.sum_le_sum
    intro i hi
    have small := (Finset.mem_filter.mp hi).2.1
    exact pow_le_pow_left₀ (P.tile i).inclination_nonneg small 2
  rw [Finset.sum_const, nsmul_eq_mul] at en
  linarith only [bound, en]

end SquarePacking.WastedSpace
