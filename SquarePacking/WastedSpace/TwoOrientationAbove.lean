module

public import SquarePacking.WastedSpace.TwoOrientationLower
public import SquarePacking.WastedSpace.TwoOrientations
public import SquarePacking.WastedSpace.GridThreshold.StrictSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sharp two-orientation waste above integers

For very small offsets the signed grid test charges every extra tile to
angular energy times the offset. If the waste is small compared with kr,
there are at least kr extra tiles, so the energy is at least of order k.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace

open GridTile

/-- The signed test removes the factor r from the lower bound on
angular energy, provided at least kr extra tiles fit. -/
private theorem high_energy {k m : ℕ} {r : ℝ} (hr : 0 < r) (hs : r ≤ retentionThreshold)
    (P : Packing (Fin (k ^ 2 + m)) (k + r) (k + r))
    (cap : ∀ i, (P.tile i).inclination ≤ retentionThreshold) (many : (k : ℝ) * r ≤ m) :
    (k : ℝ) ≤ 809 * P.angularEnergy := by
  classical
  have sign := (signed_energy_bounds hr hs P cap).1
  have nn : 0 ≤ AboveInt.nonSlitWaste P r := ENNReal.toReal_nonneg
  have le : (∑ i ∈ exceptionalTiles P retentionThreshold, (P.tile i).inclination ^ 2) ≤
      P.angularEnergy :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  apply le_of_mul_le_mul_right _ hr
  have q : (m : ℝ) ≤ 809 * r * P.angularEnergy := by
    apply le_trans _ (mul_le_mul_of_nonneg_left le (show 0 ≤ 809*r by positivity))
    refine le_trans ?_ sign
    apply le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity))
    exact mul_nonneg hr.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith only [many,q]

private theorem above_defect :
    ∃ B > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ {k m : ℕ} {r : ℝ},
      1 ≤ (k : ℝ) → 0 < r → r ≤ 1 / 2 → (k : ℝ) * r ≤ m →
      ∀ (P : Packing (Fin (k ^ 2 + m)) (k + r) (k + r)) {t : ℝ},
      0 < t → t ≤ δ → (∀ i, (P.tile i).inclination ≤ t) →
      (k : ℝ) ≤ B * (P.waste + t * P.waste ^ 2) := by
  obtain ⟨A,hA,u,hu,energy⟩ := BoundedTilt.exists_energy_bound
  obtain ⟨C,hC,v,hv,defect⟩ := BoundedTilt.exists_defect_bound
  have pos : 0 < retentionThreshold := by norm_num [retentionThreshold]
  refine ⟨max (809 * A) (C / retentionThreshold), lt_max_of_lt_left (by positivity),
    min u (min v retentionThreshold), lt_min hu (lt_min hv pos), ?_⟩
  intro k m r hk hr half many P t ht hd cap
  have hl : 1 ≤ (k : ℝ) + r := by linarith
  have he := P.waste_nonneg (zero_le_one.trans hl) (zero_le_one.trans hl)
  have hn : 0 ≤ P.waste + t * P.waste ^ 2 := by positivity
  obtain ⟨htu,h⟩ := le_min_iff.mp hd
  obtain ⟨htv,hs⟩ := le_min_iff.mp h
  rcases le_total r retentionThreshold with small | large
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left ..) hn)
    rw [mul_assoc]
    exact (high_energy hr small P (fun i => (cap i).trans hs) many).trans
      (mul_le_mul_of_nonneg_left (energy P hl ht htu cap) (by norm_num))
  · have q := defect P hl ht htv cap
    rw [Chords.integerDistance_add hr.le (by linarith), min_eq_left (by linarith)] at q
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) hn)
    rw [div_mul_eq_mul_div, le_div_iff₀ pos]
    apply le_trans _ q
    gcongr
    linarith


/-- The upper and lower bounds have the same transition at r = k^(-1/3),
uniformly down to r = 0. -/
theorem two_orientation_above_bounds :
    ∃ c > (0 : ℝ), ∀ {k : ℕ} {r : ℝ}, 4000000 ^ 3 ≤ (k : ℝ) → 0 ≤ r → r ≤ 1 / 2 →
      let w := min (k * r) ((k : ℝ) ^ (2 / 3 : ℝ))
      c * w ≤ orientationWaste 2 (k + r) ∧ orientationWaste 2 (k + r) ≤ 5 * w := by
  obtain ⟨a,ha,chord⟩ := Chords.two_angle_chord
  obtain ⟨B,hB,δ,hd,defect⟩ := above_defect
  obtain ⟨D,hD,bound⟩ := BoundedTilt.defect_interpolation (half_pos ha) hB hd
  let c := min 1 (min a (1 / D))
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  intro k r hk hr half w
  have kp : 1 ≤ (k : ℝ) := by linarith
  refine ⟨?_, two_orientation_above_upper (by exact_mod_cast kp) hr (by linarith)⟩
  have k0 := zero_le_one.trans kp
  have hl : 1 ≤ (k : ℝ) + r := by linarith
  have lp := zero_le_one.trans hl
  have grid := grid_le_orientationPackingNumber (j := 2) (by decide)
    (le_add_of_nonneg_right hr : (k : ℝ) ≤ k + r)
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le grid
  obtain ⟨P,h⟩ := packing_of_le_orientationPackingNumber hm.ge
  rw [orientationWaste,hm]
  suffices c * w ≤ P.waste by simpa [Packing.waste] using this
  have he := P.waste_nonneg lp lp
  have kr : 0 ≤ (k : ℝ) * r := by positivity
  by_cases easy : c * (k * r) ≤ P.waste
  · exact (mul_le_mul_of_nonneg_left (min_le_left ..) hc.le).trans easy
  have small := lt_of_not_ge easy
  have hkr := small.trans_le (mul_le_of_le_one_left kr (show c ≤ 1 from min_le_left ..))
  have pos : 0 < r := by
    by_contra! z
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos k0 z)) (he.trans_lt hkr)
  have many : (k : ℝ) * r ≤ m := by
    simp only [Packing.waste,Fintype.card_fin,Nat.cast_add,Nat.cast_pow] at hkr
    nlinarith
  have ca : c ≤ a := (min_le_right ..).trans (min_le_left ..)
  have cheap : P.waste < a * ((k : ℝ) + r) * r := by
    apply small.trans_le
    rw [mul_assoc]
    gcongr
    linarith
  have q := bound k0 he (fun t ht hδ low => by
    apply defect kp pos half many P ht hδ
    intro i
    have z := chord P hl (k := k) (r := r) rfl hr (by linarith) h i
    rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ a * ((k : ℝ) + r))] at z
    have zi := (min_le_iff.mp z).resolve_left (not_le_of_gt cheap)
    apply le_of_mul_le_mul_left _ (show 0 < a / 2 * (k : ℝ) by
      have := zero_lt_one.trans_le kp
      positivity)
    apply le_trans _ (zi.trans low)
    have nn := (P.tile i).inclination_nonneg
    calc
      _ = a * (k : ℝ) * ((P.tile i).inclination * (1/2)) := by ring
      _ ≤ _ := by gcongr <;> linarith)
  rw [min_eq_right (Real.rpow_le_self_of_one_le kp (by norm_num))] at q
  calc
    _ ≤ 1 / D * (k : ℝ) ^ (2 / 3 : ℝ) := mul_le_mul
      ((min_le_right ..).trans (min_le_right ..)) (min_le_right ..)
      (le_min kr (by positivity)) (by positivity)
    _ ≤ P.waste := by rwa [div_mul_eq_mul_div,one_mul,div_le_iff₀ hD,mul_comm P.waste]

end SquarePacking.WastedSpace
