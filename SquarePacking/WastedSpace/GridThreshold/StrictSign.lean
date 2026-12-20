module

public import SquarePacking.WastedSpace.GridThreshold.SlitMargin

/-! # A strict signed tile estimate

Section 7 of *Tilt scales and one extra square* gains four times the
slit width times the squared inclination when one coordinate is separated.
The weak sign for the remaining placements uses the smaller retention cutoff.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace

open GridTile

/-- An upright tile has exactly unit mass at every translation. -/
theorem gridTest_mass_of_zero_inclination {ε : ℝ} (he : 0 ≤ ε) (hes : ε ≤ 1 / 200)
    {p : ℝ → ℝ} (hp : Continuous p) (per : Function.Periodic p 1)
    (h₀ : ∀ t, 0 ≤ p t) (h₁ : ∀ t, p t ≤ 1)
    (q : UnitSquare) (axis : q.inclination = 0) :
    (∫ z in q.closedTile, gridTest ε p z) = 1 := by
  have symm (z : Point) : gridTest ε p z.swap = gridTest ε p z := by
    simp only [gridTest,extraSquareTest,Prod.fst_swap,Prod.snd_swap]
    ring
  have pp (i : ℤ) (t : ℝ) : p (t + i) = p t := by simpa using per.zsmul i t
  have periodic (i j : ℤ) (z : Point) :
      gridTest ε p (z.1 + i,z.2 + j) = gridTest ε p z := by
    simp [gridTest,extraSquareTest,retainedWeight,pp]
  have ang := (positiveTile_angle q).trans axis
  obtain ⟨meas,bd⟩ := gridTest_pointwise he hes hp h₀ h₁
  have d := periodic_tile_dissection_at (positiveTile q) (by simp [ang]) (by simp [ang])
    meas periodic (fun z => (bd z).1) (fun z => (bd z).2.1)
  rw [integral_positiveTile q symm,gridTest_cell_mass he hes hp per h₀ h₁] at d
  simpa [ang,intrinsicBox,sub_eq_zero] using d

/-- Before division by the cell mass J, the section comparison gives
a coefficient of 17 in front of the secant excess. -/
theorem gridTest_secant_margin {ε : ℝ} (he : 0 < ε) (hes : ε ≤ 1 / 200)
    {p : ℝ → ℝ} (hp : Continuous p) (per : Function.Periodic p 1)
    (h₀ : ∀ t, 0 ≤ p t) (h₁ : ∀ t, p t ≤ 1)
    (zeroNear : ∀ (j : ℤ) (t : ℝ), |t - j| ≤ 3 / 25 → p t = 0)
    (hmean : 3 / 5 ≤ ∫ t in (0 : ℝ)..1, p t)
    (q : UnitSquare) (small : q.inclination ≤ 1 / 100)
    (near : nearGridLine q) (far : offGridCenter q) :
    17 * ε * (1 / Real.cos q.inclination - 1) ≤
      (1 - ε) ^ 2 * (1 + 200 * ε * retainedMean ε p) *
        ((∫ z in q.closedTile, gridTest ε p z) - 1) := by
  rcases q.inclination_nonneg.eq_or_lt with axis | tilt
  · rw [gridTest_mass_of_zero_inclination he.le hes hp per h₀ h₁ q axis.symm,← axis]
    simp
  have ax := gridTest_deficit_le_slit_loss q he.le hes hp per h₀ h₁ zeroNear hmean small near
  have raw := raw_deficit_add_slit_loss q he.le hes tilt small far
  linarith only [ax,raw]

/-- Section 7's explicit margin, up to and including slit width 1/200
and inclination 1/100. Only one centre coordinate must be separated. -/
theorem gridTest_explicit_margin {ε : ℝ} (he : 0 < ε) (hes : ε ≤ 1 / 200)
    {p : ℝ → ℝ} (hp : Continuous p) (per : Function.Periodic p 1)
    (h₀ : ∀ t, 0 ≤ p t) (h₁ : ∀ t, p t ≤ 1)
    (zeroNear : ∀ (j : ℤ) (t : ℝ), |t - j| ≤ 3 / 25 → p t = 0)
    (hmean : 3 / 5 ≤ ∫ t in (0 : ℝ)..1, p t)
    (q : UnitSquare) (small : q.inclination ≤ 1 / 100)
    (near : nearGridLine q) (far : offGridCenter q) :
    1 + 4 * ε * q.inclination ^ 2 ≤ ∫ z in q.closedTile, gridTest ε p z := by
  have gain := gridTest_secant_margin he hes hp per h₀ h₁ zeroNear hmean q small near far
  have sec := sq_div_two_le_secant_sub_one (θ := q.inclination)
    (by rw [abs_of_nonneg q.inclination_nonneg]; linarith)
  obtain ⟨jp,ju⟩ := gridTest_normalizer he.le hes hp h₀ h₁
  have cost := mul_le_mul_of_nonneg_right (ju.trans (by linarith : 1 + 200 * ε ≤ 2))
    (show 0 ≤ ε * q.inclination ^ 2 by positivity)
  apply le_of_mul_le_mul_left _ jp
  linarith only [gain,cost,mul_le_mul_of_nonneg_left sec he.le,
    mul_nonneg he.le (sq_nonneg q.inclination)]

/-- On the smaller range, combine the explicit gain with the weak sign
when neither coordinate is separated. -/
theorem gridTest_signed_margin {ε : ℝ} (he : 0 < ε) (he' : ε ≤ retentionThreshold)
    {p : ℝ → ℝ} (hp : Continuous p) (per : Function.Periodic p 1)
    (h₀ : ∀ t, 0 ≤ p t) (h₁ : ∀ t, p t ≤ 1)
    (zeroNear : ∀ (j : ℤ) (t : ℝ), |t - j| ≤ 3 / 25 → p t = 0)
    (hmean : 3 / 5 ≤ ∫ t in (0 : ℝ)..1, p t)
    (q : UnitSquare) (ha : q.inclination ≤ retentionThreshold) (near : nearGridLine q) :
    let mass := ∫ z in q.closedTile, gridTest ε p z
    1 ≤ mass ∧ (offGridCenter q → 1 + ε * q.inclination ^ 2 ≤ mass) := by
  intro mass
  have slit : ε ≤ 1 / 200 := he'.trans (by norm_num [retentionThreshold])
  have small : q.inclination ≤ 1 / 100 := ha.trans (by norm_num [retentionThreshold])
  by_cases far : offGridCenter q
  · have h := gridTest_explicit_margin he slit hp per h₀ h₁ zeroNear hmean q small near far
    have nn := mul_nonneg he.le (sq_nonneg q.inclination)
    unfold mass
    exact ⟨by linarith only [h,nn], fun _ => by linarith only [h,nn]⟩
  refine ⟨?_,fun h => (far h).elim⟩
  rcases q.inclination_nonneg.eq_or_lt with axis | tilt
  · exact (gridTest_mass_of_zero_inclination he.le slit hp per h₀ h₁ q axis.symm).ge
  by_cases lo : slitOverlapLoss ε q ≤ q.inclination ^ 2 / 80
  · exact gridTest_mass_near_of_small_overlap_loss q he.le slit hp per h₀ h₁ zeroNear
      hmean small near lo
  by_cases raw : -(800 * ε * q.inclination ^ 2) < 1 - ∫ z in q.closedTile, extraSquareTest ε z
  · have cores := slitCoversCores_of_deficit q he he' tilt ha (lt_of_not_ge lo) raw
    exact gridTest_mass_of_core_coverage q he slit hp per h₀ h₁ zeroNear tilt small cores
  have comp := gridTest_deficit_comparison q he.le (by linarith) hp per h₀ h₁
  have jp := (gridTest_normalizer he.le slit hp h₀ h₁).1
  have pos := pos_of_mul_pos_right jp (sq_nonneg _)
  apply le_of_mul_le_mul_left _ pos
  unfold mass
  linarith only [comp,raw]

open Classical in
/-- Section 7's energy bounds, allowing any number of extra tiles. Here S sums
over tiles separated from both grid lines by more than 1/10. The larger set
in S' requires only one coordinate separated from its grid line by 1/20. -/
theorem signed_energy_bounds_explicit {k m : ℕ} {ε : ℝ} (he : 0 < ε) (he' : ε ≤ retentionThreshold)
    (P : Packing (Fin (k ^ 2 + m)) (k + ε) (k + ε))
    (small : ∀ i, (P.tile i).inclination ≤ retentionThreshold) :
    let S := ∑ i ∈ exceptionalTiles P retentionThreshold, (P.tile i).inclination ^ 2
    let S' := ∑ i ∈ Finset.univ.filter (fun i => offGridCenter (P.tile i)),
      (P.tile i).inclination ^ 2
    (m : ℝ) + AboveInt.nonSlitWaste P ε / 2 + 4 * ε * S' ≤ 812 * ε * S ∧
      P.angularEnergy ≤ 40 * P.waste + 41 * S := by
  intro S S'
  obtain ⟨p, hp, per, h₀, h₁, hz, hm⟩ := exists_axial_profile
  have hes : ε ≤ 1 / 200 := he'.trans (by norm_num [retentionThreshold])
  constructor
  · have total := extra_add_half_nonSlitWaste_le_gridTest_deficit he.le hes hp per h₀ h₁ P
    apply le_trans (add_le_add_left total _)
    unfold S S' exceptionalTiles
    rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases near : nearGridLine (P.tile i)
    · simp only [near, not_true_eq_false, and_false, ite_false, mul_zero]
      split
      · rename_i far
        have tilt : (P.tile i).inclination ≤ 1 / 100 :=
          (small i).trans (by norm_num [retentionThreshold])
        linarith only [gridTest_explicit_margin he hes hp per h₀ h₁ hz hm
          (P.tile i) tilt near far]
      · linarith only [(gridTest_signed_margin he he' hp per h₀ h₁ hz hm
          (P.tile i) (small i) near).1]
    · have bound := gridTest_deficit_le (P.tile i) he.le (by linarith) hp per h₀ h₁
      simp only [small i, near, not_false_eq_true, and_self, ite_true]
      split <;> linarith only [bound, mul_nonneg he.le (sq_nonneg (P.tile i).inclination)]
  · have ax := cutoffEnergy_le_waste_add_exceptionalEnergy P he.le (by linarith)
      (show retentionThreshold ≤ 1 / 100 by norm_num [retentionThreshold])
      (fun _ => 1) (fun _ => le_rfl) (fun i h => (not_lt_of_ge (small i) h).elim)
    simpa only [cutoffEnergy, one_mul, Packing.angularEnergy, sub_self, add_zero] using ax

open Classical in
/-- The unit coefficient used by the rest of the grid argument. Every
exceptional tile belongs to the larger set, so S' - S is nonnegative. -/
theorem signed_energy_bounds {k m : ℕ} {ε : ℝ} (he : 0 < ε) (he' : ε ≤ retentionThreshold)
    (P : Packing (Fin (k ^ 2 + m)) (k + ε) (k + ε))
    (small : ∀ i, (P.tile i).inclination ≤ retentionThreshold) :
    let S := ∑ i ∈ exceptionalTiles P retentionThreshold, (P.tile i).inclination ^ 2
    let S' := ∑ i ∈ Finset.univ.filter (fun i => offGridCenter (P.tile i)),
      (P.tile i).inclination ^ 2
    (m : ℝ) + AboveInt.nonSlitWaste P ε / 2 + ε * S' ≤ 809 * ε * S ∧
      P.angularEnergy ≤ 40 * P.waste + 41 * S := by
  intro S S'
  obtain ⟨gain,energy⟩ := signed_energy_bounds_explicit he he' P small
  have sub : S ≤ S' := by
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => sq_nonneg _)
    intro i hi
    obtain ⟨mem,_,notNear⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨mem,Or.inl fun j => ?_⟩
    by_contra! close
    exact notNear (Or.inl ⟨j,by linarith⟩)
  change (m : ℝ) + _ + 4 * ε * S' ≤ 812 * ε * S at gain
  exact ⟨by linarith only [gain,mul_le_mul_of_nonneg_left sub he.le],energy⟩

end SquarePacking.WastedSpace
