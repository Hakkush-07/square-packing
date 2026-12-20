module

public import SquarePacking.WastedSpace.TiltScales.SignedCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Axial comparison on the retained tiles

The auxiliary weight is between 1/2 and 3/2 and has mean one on every
upright tile. Applying the cell comparison before summing over tiles
removes any dependence on the angular energy of the omitted tiles.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.TiltScales

open GridTile

variable {k n : ℕ} {r K : ℝ}

open Classical in
private theorem axial_test (k : ℕ) (hr : 0 < r) (small : r ≤ 3 / 25) :
    ∃ H : Point → ℝ, Continuous H ∧ (∀ z, H z ∈ Icc (1/2) (3/2)) ∧
      (∫ z in rect (k + r) (k + r), H z) ≤ ((k : ℝ) + r) ^ 2 ∧
      (∀ q : UnitSquare, q.inclination = 0 → (∫ z in q.closedTile, H z) = 1) ∧
      ∀ q : UnitSquare, q.inclination ≤ 1 / 100 →
        q.inclination ^ 2 + 80 * (1 - ∫ z in q.closedTile, H z) ≤
          if nearGridLine q then 0 else 41 * q.inclination ^ 2 := by
  classical
  obtain ⟨p, hp, per, h₀, h₁, hz, hm⟩ := exists_axial_profile
  let μ := ∫ t in (0 : ℝ)..1, p t
  let F (z : Point) := p z.1 + p z.2
  let H (z : Point) := (1 - μ / 2) + F z / 4
  have hμ : 0 ≤ μ := intervalIntegral.integral_nonneg zero_le_one fun t _ => h₀ t
  have hμ' : μ ≤ 1 := by
    simpa [μ] using intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (hp.intervalIntegrable ..) intervalIntegrable_const (fun t _ => h₁ t)
  have cf : Continuous F := by unfold F; fun_prop
  have avg {S : Set Point} (compact : IsCompact S) :
      (∫ z in S, H z) = volume.real S * (1 - μ / 2) + (∫ z in S, F z) / 4 := by
    unfold H
    rw [integral_add (integrableOn_const compact.measure_lt_top.ne)
      ((cf.continuousOn.integrableOn_compact compact).div_const _), setIntegral_const,
      integral_div, smul_eq_mul]
  have tile (q : UnitSquare) :
      |(∫ z in q.closedTile, F z) - 2 * μ| ≤ 2 * q.inclination ^ 2 :=
    abs_axial_mass_sub_mean q hp per h₀ h₁
  have eq (q : UnitSquare) : (∫ z in q.closedTile, H z) =
      1 - μ / 2 + (∫ z in q.closedTile, F z) / 4 := by
    rw [avg q.isCompact_closedTile, measureReal_def, q.volume_closedTile,
      ENNReal.toReal_one, one_mul]
  refine ⟨H, by unfold H; fun_prop, ?_, ?_, ?_, ?_⟩
  · intro z
    dsimp [H, F]
    exact ⟨by linarith [h₀ z.1, h₀ z.2], by linarith [h₁ z.1, h₁ z.2]⟩
  · have ha : 0 ≤ (k : ℝ) + r := by positivity
    rw [avg (S := rect (k + r) (k + r)) (isCompact_Icc.prod isCompact_Icc),
      measureReal_def, Packing.volume_rect ha,
      ENNReal.toReal_ofReal (mul_nonneg ha ha)]
    have b := integral_axial_board k hr.le small hp per hz
    change (∫ z in rect (k + r) (k + r), F z) = 2 * (k + r) * ((k : ℝ) * μ) at b
    linarith only [b, mul_nonneg (mul_nonneg ha hr.le) hμ]
  · intro q axis
    have h := tile q
    rw [axis] at h
    rw [eq]
    linarith only [(abs_le.mp h).1, (abs_le.mp h).2]
  · intro q small
    rw [eq]
    split
    · rename_i near
      have pos := axial_mass_near_grid_line q hp per h₁ hz hm small near
      change q.inclination ^ 2 / 20 ≤ (∫ z in q.closedTile, F z) - 2 * μ at pos
      linarith only [pos]
    · linarith only [(abs_le.mp (tile q)).1]

/-- Compare retained energy with exceptional energy before using any
bound on the discarded tilts. The constant D is independent of K. -/
theorem retained_energy_bound :
    ∃ D η : ℝ, 0 < D ∧ 0 < η ∧ ∀ {K r : ℝ}, AboveInt.slitThresholdConst ≤ K →
      0 < r → r ≤ η → (2 * K + AboveInt.slitThresholdConst) * r ≤ 1 / 100 →
      ∀ {k n : ℕ} (P : Packing (Fin n) (k + r) (k + r)),
      let w := fun i => gridCutoff K r (P.tile i)
      cutoffEnergy P w ≤ 80 * (P.waste + D / (K * r) * AboveInt.nonSlitWaste P r) +
        41 * exceptionalEnergy P w := by
  classical
  obtain ⟨D, η, hD, hη, cell⟩ := exists_gridCutoff_test_balance
  refine ⟨D, min η (3 / 25), hD, lt_min hη (by norm_num), ?_⟩
  intro K r hK hr small cap k n P w
  have hb : 0 < AboveInt.slitThresholdConst := by norm_num [AboveInt.slitThresholdConst]
  obtain ⟨tiny, narrow⟩ := le_min_iff.mp small
  obtain ⟨H, cont, bounds, board, upright, estimate⟩ := axial_test k hr narrow
  have cost (q : UnitSquare) : (∫ z in q.closedTile, |1 - H z|) ≤ 1 := by
    have h := integral_mono (μ := volume.restrict q.closedTile)
      ((continuous_const.sub cont).abs.continuousOn.integrableOn_compact q.isCompact_closedTile)
      (integrableOn_const (by simp) (C := (1:ℝ)))
      (fun z => show |1 - H z| ≤ 1 by
        rw [abs_le]; constructor <;> linarith only [(bounds z).1, (bounds z).2])
    simpa [setIntegral_const, measureReal_def] using h
  have grid := cell hK hr tiny P H cont.measurable
    ⟨2, fun z => abs_le.mpr ⟨by linarith [(bounds z).1], by linarith [(bounds z).2]⟩⟩
    (fun z => by linarith [(bounds z).1]) (fun z _ => (bounds z).1)
    zero_le_one (fun i => cost _)
  have unit (i) : (∫ z in ((integerGrid (k+1) (k+1)).tile i).closedTile, H z) = 1 :=
    upright _ (gridSquare_inclination _)
  simp only [unit, sub_self, abs_zero, Finset.sum_const_zero, add_zero, one_mul] at grid
  let gap (i) := 1 - ∫ z in (P.tile i).closedTile, H z
  have step (i) : w i * (P.tile i).inclination ^ 2 + 80 * (w i * gap i) ≤
      41 * (if nearGridLine (P.tile i) then 0 else w i * (P.tile i).inclination ^ 2) := by
    by_cases low : (P.tile i).inclination ≤ (2 * K + AboveInt.slitThresholdConst) * r
    · have h := mul_le_mul_of_nonneg_left (estimate (P.tile i) (low.trans cap))
        (show 0 ≤ w i from (gridCutoff_mem ..).1)
      unfold gap
      split <;> split at h <;> first | contradiction | linarith only [h]
    · simp [w, gridCutoff_zero (hb.trans_le hK) hr _ (lt_of_not_ge low)]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at total
  rw [Packing.waste, Fintype.card_fin]
  dsimp only [cutoffEnergy, exceptionalEnergy, gap, w] at total ⊢
  linarith only [board, total, grid,
    show 0 ≤ AboveInt.nonSlitWaste P r from ENNReal.toReal_nonneg]

/-- Once K is large the cost of replacing the cutoff on each cell is
at most the exceptional energy. Both bounds are independent of K. -/
theorem retained_comparison :
    ∃ K₀ > (0 : ℝ), ∀ K ≥ K₀, ∃ η > (0 : ℝ), ∀ {k n : ℕ} {r : ℝ},
      k ^ 2 < n → 0 < r → r ≤ η → ∀ P : Packing (Fin n) (k + r) (k + r),
      let w := fun i => gridCutoff K r (P.tile i)
      let S := exceptionalEnergy P w
      AboveInt.nonSlitWaste P r ≤ 3236 * r * S ∧
      cutoffEnergy P w ≤ 80 * P.waste + 42 * S := by
  obtain ⟨K₁, η₁, step, hη₁, signed⟩ := signed_cutoff
  obtain ⟨D, η₂, hD, hη₂, axial⟩ := retained_energy_bound
  have hB : 0 < AboveInt.slitThresholdConst := by norm_num [AboveInt.slitThresholdConst]
  refine ⟨max K₁ (80 * 3236 * D), lt_max_of_lt_left (hB.trans_le step), ?_⟩
  intro K large
  obtain ⟨low, high⟩ := max_le_iff.mp large
  have hK := hB.trans_le (step.trans low)
  let R := 2 * K + AboveInt.slitThresholdConst
  have hR : 0 < R := by unfold R; positivity
  have ht : 0 < retentionThreshold := by norm_num [retentionThreshold]
  refine ⟨min (min η₁ η₂) (retentionThreshold / R), by positivity, ?_⟩
  intro k n r hn hr tiny P w S
  obtain ⟨sm, limit⟩ := le_min_iff.mp tiny
  obtain ⟨tiny₁, tiny₂⟩ := le_min_iff.mp sm
  have le : R * r ≤ retentionThreshold := by rwa [mul_comm, ← le_div_iff₀ hR]
  have nn (i) : 0 ≤ w i := (gridCutoff_mem ..).1
  have hs : 0 ≤ S := exceptionalEnergy_nonneg P nn
  have off : AboveInt.nonSlitWaste P r ≤ 3236 * r * S := by
    have card : (k : ℝ) ^ 2 + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hn
    linarith only [signed low hr tiny₁ le P, card, mul_nonneg hr.le (retainedOffEnergy_nonneg P nn)]
  have paid : 80 * (D / (K * r) * AboveInt.nonSlitWaste P r) ≤ S := by
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left off hD.le,
      mul_le_mul_of_nonneg_right high (mul_nonneg hr.le hs)]
  refine ⟨off, ?_⟩
  have b := axial (step.trans low) hr tiny₂ (le.trans (by norm_num [retentionThreshold])) P
  linarith only [paid, b]

end SquarePacking.WastedSpace.TiltScales
