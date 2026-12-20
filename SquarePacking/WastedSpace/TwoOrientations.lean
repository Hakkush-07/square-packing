module

public import SquarePacking.WastedSpace.Orientations
public import SquarePacking.WastedSpace.Staircase.Short
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two-orientation upper bounds near the integers

Use a grid or the general two-band bound above an integer. Below an integer
choose the stack height to match the shortfall, even when it is very small.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace

open Staircase

/-- Above k we switch between an upright grid and a pair of tilted bands. -/
theorem two_orientation_above_fits {k : ℕ} {r : ℝ}
    (hk : 4000000 ^ 3 ≤ (k : ℝ)) (hr : 0 ≤ r) (half : r ≤ 1 / 2) :
    ∃ β : ℝ, Fits {0, β} (box (k + r) (k + r))
      (((k : ℝ) + r) ^ 2 - 72 * min (k * r) ((k : ℝ) ^ (2 / 3 : ℝ))) := by
  have kp : 1 ≤ (k : ℝ) := by linarith
  have k0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  rcases le_total ((k : ℝ)*r) ((k : ℝ) ^ (2 / 3 : ℝ)) with grid|bands
  · rw [min_eq_left grid]
    refine ⟨0, (Fits.grid (A := ({0,0} : Set ℝ)) (by simp) k k).mono ?_ ?_⟩
    · rintro z ⟨a,b,c,d⟩
      exact ⟨a,by linarith,c,by linarith⟩
    · nlinarith
  · rw [min_eq_right bands]
    obtain ⟨β,fit⟩ := two_orientation_fits (hk.trans (le_add_of_nonneg_right hr))
    refine ⟨β,fit.lower ?_⟩
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ (k : ℝ) + r)
      (show (k : ℝ) + r ≤ 2 * k by linarith) (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [Real.mul_rpow (by norm_num) k0] at h
    have two : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (2 / 3 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    linarith only [h,mul_le_mul_of_nonneg_right two (Real.rpow_nonneg k0 (2 / 3))]

/-- Above k we can switch to the grid when r is small. -/
theorem two_orientation_above_upper {k : ℕ} {r : ℝ}
    (hk : 4000000 ^ 3 ≤ (k : ℝ)) (hr : 0 ≤ r) (half : r ≤ 1 / 2) :
    orientationWaste 2 (k + r) ≤ 72 * min (k * r) ((k : ℝ) ^ (2 / 3 : ℝ)) := by
  classical
  obtain ⟨β,fit⟩ := two_orientation_above_fits hk hr half
  apply restricted_of_fits (by linarith) {0, β}
  · exact (Finset.card_insert_le ..).trans (by simp)
  · simpa using fit

/-- For both the size and count versions the scale is the larger of a
square root and a cube root. These are the four inputs for the short bands. -/
private theorem scale_bounds {k a : ℝ} (hk : 16000000 ^ 3 ≤ k)
    (lo : 0 ≤ a) (hi : a ≤ k ^ 2) :
    let u := max (Real.sqrt k) (a ^ (1 / 3 : ℝ))
    2 ≤ u ∧ 16000000 * u ≤ k ∧ k ≤ u ^ 2 ∧ a ≤ u ^ 3 := by
  intro u
  have kp : 0 < k := by linarith
  have ks := Real.sq_sqrt kp.le
  have sp := Real.sqrt_nonneg k
  have ap := Real.rpow_nonneg lo (1 / 3)
  have e : (a ^ (1 / 3 : ℝ)) ^ 3 = a := by
    simpa using Real.rpow_inv_natCast_pow lo (by decide : (3 : ℕ) ≠ 0)
  have sl : Real.sqrt k ≤ u := le_max_left ..
  have al : a ^ (1 / 3 : ℝ) ≤ u := le_max_right ..
  have ub : u ^ 3 ≤ k ^ 2 := by
    unfold u
    rcases le_total (Real.sqrt k) (a ^ (1 / 3 : ℝ)) with h|h
    · rwa [max_eq_right h,e]
    · rw [max_eq_left h, pow_succ, ks]
      have sk : Real.sqrt k ≤ k := by nlinarith
      exact (mul_le_mul_of_nonneg_left sk kp.le).trans_eq (sq _).symm
  refine ⟨by nlinarith,?_,ks.symm.le.trans (pow_le_pow_left₀ sp sl 2),
    e.symm.le.trans (pow_le_pow_left₀ ap al 3)⟩
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) kp.le
  rw [mul_pow]
  linarith only [ub, mul_le_mul_of_nonneg_right hk (sq_nonneg k)]

private theorem below_of_scale {k : ℕ} {r u : ℝ} (hr : 0 < r) (half : r ≤ 1 / 2)
    (hu : 2 ≤ u) (wide : 16000000 * u ≤ k)
    (sq : (k : ℝ) ≤ u ^ 2) (cube : (k : ℝ) ^ 2 * r ≤ u ^ 3) :
    orientationWaste 2 (k - r) ≤ 60 * u := by
  classical
  obtain ⟨β,fit⟩ := Staircase.two_short hr half hu wide sq cube
  apply restricted_of_fits (by linarith) {0, β}
  · exact (Finset.card_insert_le ..).trans (by simp)
  · simpa using fit

/-- Below k the short stacks use just one nonzero angle. -/
theorem two_orientation_below_fits {k : ℕ} {r : ℝ}
    (hk : 16000000 ^ 3 ≤ (k : ℝ)) (hr : 0 < r) (half : r ≤ 1 / 2) :
    ∃ β : ℝ, Fits {0, β} (box (k - r) (k - r))
      (((k : ℝ) - r) ^ 2 - 60 * max (Real.sqrt k) (((k : ℝ) ^ 2 * r) ^ (1 / 3 : ℝ))) := by
  obtain ⟨hu,wide,sq,cube⟩ := scale_bounds hk (show 0 ≤ (k : ℝ) ^ 2 * r by positivity)
    (mul_le_of_le_one_right (sq_nonneg _) (by linarith))
  exact two_short hr half hu wide sq cube

/-- Uniform in the shortfall r, down to arbitrarily small positive r. -/
theorem two_orientation_below_upper {k : ℕ} {r : ℝ}
    (hk : 16000000 ^ 3 ≤ (k : ℝ)) (hr : 0 < r) (half : r ≤ 1 / 2) :
    orientationWaste 2 (k - r) ≤
      60 * max (Real.sqrt k) (((k : ℝ) ^ 2 * r) ^ (1 / 3 : ℝ)) := by
  classical
  obtain ⟨β,fit⟩ := two_orientation_below_fits hk hr half
  apply restricted_of_fits (by linarith) {0, β}
  · exact (Finset.card_insert_le ..).trans (by simp)
  · simpa using fit

/-- Strict compression with the upright direction and a single additional tilt. -/
theorem two_orientation_compression_witness {k : ℕ} (hk : 16000000 ^ 3 ≤ (k : ℝ)) :
    ∃ (L β : ℝ) (n : ℕ) (P : Packing (Fin n) L L), 0 ≤ L ∧ L < k ∧
      (k : ℝ) ^ 2 - n ≤ 62 * Real.sqrt k ∧ ∀ i, (P.tile i).angle ∈ ({0, β} : Set ℝ) := by
  let u := Real.sqrt k
  have sq : u ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have big : 16000000 ≤ u := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Real.sqrt_nonneg _)
    rw [sq]; linarith
  have up : 0 < u := by linarith
  have wide : 16000000 * u ≤ (k : ℝ) := by nlinarith
  have half : 1 / u ≤ 1 / 2 := (div_le_iff₀ up).mpr (by linarith)
  have cube : (k : ℝ) ^ 2 * (1 / u) ≤ u ^ 3 := by
    rw [← sq, ← mul_div_assoc]
    apply (div_le_iff₀ up).mpr
    exact le_of_eq (by ring)
  have hr : 0 < 1 / u := by positivity
  obtain ⟨β,fit⟩ := Staircase.two_short hr half (by linarith) wide sq.symm.le cube
  obtain ⟨n,P,loss,angle⟩ := fit.toPacking
  have eq : (k : ℝ) * (1 / u) = u := by
    rw [← sq, pow_two, mul_assoc, mul_one_div_cancel up.ne', mul_one]
  refine ⟨k - 1 / u,β,n,P,by linarith,by linarith,?_,angle⟩
  change (k : ℝ) ^ 2 - n ≤ 62 * u
  linarith only [loss,eq,sq_nonneg (1 / u)]

/-- Strict compression already occurs at side k - 1/√k with only O(√k) deletions. -/
theorem two_orientation_compression {k : ℕ} (hk : 16000000 ^ 3 ≤ (k : ℝ)) :
    ∃ L : ℝ, 0 ≤ L ∧ L < k ∧
      (k : ℝ) ^ 2 - orientationPackingNumber 2 L ≤ 62 * Real.sqrt k := by
  classical
  obtain ⟨L,β,n,P,hl,lt,loss,angle⟩ := two_orientation_compression_witness hk
  have hp : P.UsesAtMost 2 := by
    refine ⟨{orientation 0,orientation β},(Finset.card_insert_le ..).trans (by simp),?_⟩
    intro i
    rcases (show (P.tile i).angle = 0 ∨ (P.tile i).angle = β by simpa using angle i) with h|h
      <;> simp [h]
  have z := orientationWaste_le hl P hp
  rw [orientationWaste,Packing.waste,Fintype.card_fin] at z
  exact ⟨L,hl,lt,by linarith⟩

/-- For a prescribed number of deletions the grid handles small m. For
larger m choose the shortfall so that 2kr covers m minus the band cost. -/
theorem two_orientation_deletions_upper {k m : ℕ}
    (hk : 16000000 ^ 3 ≤ (k : ℝ)) (hm : m ≤ k) :
    ∃ L : ℝ, 0 ≤ L ∧ L ≤ k ∧
      L ^ 2 - ((k ^ 2 - m : ℕ) : ℝ) ≤
        min (m : ℝ) (61 * max (Real.sqrt k) (((k : ℝ) * m) ^ (1 / 3 : ℝ))) ∧
      ∃ P : Packing (Fin (k ^ 2 - m)) L L, P.UsesAtMost 2 := by
  have kp : 0 < (k : ℝ) := by linarith
  have mk : (m : ℝ) ≤ k := by exact_mod_cast hm
  have count : m ≤ k ^ 2 := hm.trans (by nlinarith)
  have cast : ((k ^ 2 - m : ℕ) : ℝ) = (k : ℝ) ^ 2 - m := by
    rw [Nat.cast_sub count,Nat.cast_pow]
  have bound : (k : ℝ) * m ≤ (k : ℝ) ^ 2 := by nlinarith
  let u := max (Real.sqrt k) (((k : ℝ) * m) ^ (1 / 3 : ℝ))
  obtain ⟨hu,wide,sq,cube⟩ := scale_bounds hk (by positivity) bound
  change 2 ≤ u at hu
  by_cases small : (m : ℝ) ≤ 61 * u
  · refine ⟨k,kp.le,le_rfl,?_,packing_of_le_orientationPackingNumber
      ((Nat.sub_le _ _).trans (grid_le_orientationPackingNumber (by decide) le_rfl))⟩
    rw [cast,min_eq_left small]
    linarith
  let r := (m - 60 * u) / (2 * k)
  have hr : 0 < r := div_pos (by linarith) (by positivity)
  have half : r ≤ 1 / 2 := (div_le_iff₀ (by positivity : 0 < 2 * (k : ℝ))).mpr (by linarith)
  have eq : r * (2 * k) = m - 60 * u := div_mul_cancel₀ _ (by positivity)
  have cub : (k : ℝ) ^ 2 * r ≤ u ^ 3 := by
    apply le_trans _ cube
    linarith only [congrArg (fun x : ℝ => x * k) eq, mul_nonneg kp.le (Nat.cast_nonneg m),
      mul_nonneg kp.le (show 0 ≤ u by linarith)]
  have loss := below_of_scale hr half hu wide sq cub
  refine ⟨k-r,by linarith,by linarith,?_,packing_of_le_orientationPackingNumber ?_⟩
  · rw [cast,min_eq_right (le_of_not_ge small)]
    nlinarith
  · unfold orientationWaste at loss
    apply (Nat.cast_le (α := ℝ)).mp
    rw [cast]
    linarith only [loss,eq,sq_nonneg r]

end SquarePacking.WastedSpace
