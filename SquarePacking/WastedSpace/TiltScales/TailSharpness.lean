module

public import SquarePacking.WastedSpace.Staircase.Tail
public import SquarePacking.WastedSpace.TiltCounts
public import SquarePacking.WastedSpace.Orientations
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Matching examples for the inclination tail

The lower bound counts tiles of exactly the specified inclination, even at π/4.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking

/-- The number of tiles at one exact unsigned inclination. -/
def Packing.tiltMultiplicity {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (x : ℝ) : ℕ :=
  (Finset.univ.filter fun i => (P.tile i).inclination = x).card

theorem Packing.tiltMultiplicity_le_tiltTail {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (x : ℝ) :
    P.tiltMultiplicity x ≤ P.tiltTail x := by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨a,b.ge⟩

namespace WastedSpace

namespace TiltScales

private theorem exact_count {n : ℕ} {L x : ℝ} (P : Packing (Fin n) L L)
    (xp : 0 < x) (xu : x ≤ Real.pi / 4) :
    (∑ i, if (P.tile i).angle = x then (1 : ℝ) else 0) ≤ P.tiltMultiplicity x := by
  rw [Finset.sum_boole]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro i hi
  obtain ⟨a,e⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨a,?_⟩
  rw [UnitSquare.inclination,e,Real.Angle.toReal_coe_eq_self_iff.mpr
    (by constructor <;> linarith [Real.pi_pos]),abs_of_pos (by positivity)]
  ring

private theorem targets {L : ℝ} (large : 4000000 ^ 5 ≤ L) :
    ∃ β γ : ℝ, γ * L ^ (1 / 5 : ℝ) ∈ Icc (1 : ℝ) 6 ∧
      ∀ x : ℝ, L ^ (-2 / 5 : ℝ) ≤ x → x ≤ Real.pi / 4 →
        ∃ (n : ℕ) (P : Packing (Fin n) L L) (α : ℝ),
          P.waste ≤ 5800 * L ^ (3 / 5 : ℝ) ∧
          (∀ i, (P.tile i).angle ∈ ({0, β, γ, x, α} : Set ℝ)) ∧
          L ^ (6 / 5 : ℝ) ≤ 16000000000 * P.tiltMultiplicity x * x ^ (3 / 2 : ℝ) := by
  have lp : 0 < L := by linarith
  let v := L ^ (1 / 5 : ℝ)
  have eq : v ^ 5 = L := by unfold v; rw [← Real.rpow_mul_natCast lp.le]; norm_num
  have hv : 4000000 ≤ v := by
    apply le_of_pow_le_pow_left₀ (by decide : (5 : ℕ) ≠ 0) (Real.rpow_nonneg lp.le _)
    rwa [eq]
  have vp : 0 < v := by linarith
  obtain ⟨β,γ,gs,family⟩ := Staircase.quintic_tail hv
  rw [eq] at family
  refine ⟨β,γ,gs,?_⟩
  intro x lo hi
  have xp := (Real.rpow_pos_of_pos lp _).trans_le lo
  have sp := Real.sqrt_pos.mpr xp
  have sv : 1 ≤ v * Real.sqrt x := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt lo) vp.le)
    unfold v
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul lp.le, ← Real.rpow_add lp]; norm_num
  obtain ⟨n,P,α,waste,ang,cnt⟩ := family (Real.sqrt x) sp sv
  rw [Real.sq_sqrt xp.le] at ang cnt
  have v3 : v ^ 3 = L ^ (3 / 5 : ℝ) := by
    unfold v; rw [← Real.rpow_mul_natCast lp.le]; norm_num
  have v6 : v ^ 6 = L ^ (6 / 5 : ℝ) := by
    unfold v; rw [← Real.rpow_mul_natCast lp.le]; norm_num
  have s3 : (Real.sqrt x) ^ 3 = x ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast xp.le]; norm_num
  refine ⟨n,P,α,by rwa [v3] at waste,ang,?_⟩
  have a := (div_le_iff₀ (by positivity : 0 < 16000000000 * (Real.sqrt x) ^ 3)).mp
    (cnt.trans (exact_count P xp hi))
  rw [v6,s3] at a
  linarith only [a]

end TiltScales

/-- Every target in the range of the upper tail estimate is attained up
to absolute factors. The packing may depend on the target. -/
theorem tilt_tail_sharp {L x : ℝ} (large : 4000000 ^ 5 ≤ L)
    (lo : L ^ (-2 / 5 : ℝ) ≤ x) (hi : x ≤ Real.pi / 4) :
    ∃ (n : ℕ) (P : Packing (Fin n) L L), P.UsesAtMost 5 ∧
      P.waste ≤ 5800 * L ^ (3 / 5 : ℝ) ∧
      L ^ (6 / 5 : ℝ) ≤ 16000000000 * P.tiltMultiplicity x * x ^ (3 / 2 : ℝ) := by
  classical
  obtain ⟨β,γ,_,family⟩ := TiltScales.targets large
  obtain ⟨n,P,α,waste,ang,cnt⟩ := family x lo hi
  refine ⟨n,P,⟨{orientation 0,orientation β,orientation γ,orientation x,orientation α},
    ?_,fun i => ?_⟩,waste,cnt⟩
  · repeat' first | apply (Finset.card_insert_le ..).trans | apply Nat.succ_le_succ
    simp
  · have a := ang i
    simp only [mem_insert_iff,mem_singleton_iff] at a
    rcases a with e | e | e | e | e <;> simp [e]

/-- At the original larger inclination γ, of order L^(-1/5), four
orientations suffice for order L^(3/2) tiles at that inclination. -/
theorem four_orientation_tail_sharp {L : ℝ} (large : 4000000 ^ 5 ≤ L) :
    ∃ (x : ℝ) (n : ℕ) (P : Packing (Fin n) L L),
      1 ≤ x * L ^ (1 / 5 : ℝ) ∧ x * L ^ (1 / 5 : ℝ) ≤ 6 ∧
      P.UsesAtMost 4 ∧ P.waste ≤ 5800 * L ^ (3 / 5 : ℝ) ∧
      L ^ (3 / 2 : ℝ) ≤ 576000000000 * P.tiltMultiplicity x := by
  classical
  obtain ⟨β,γ,⟨gl,gu⟩,family⟩ := TiltScales.targets large
  have lp : 0 < L := by linarith
  let v := L ^ (1 / 5 : ℝ)
  have vp : 0 < v := by unfold v; positivity
  have hv : 4000000 ≤ v := by
    apply le_of_pow_le_pow_left₀ (by decide : (5 : ℕ) ≠ 0) vp.le
    unfold v; rw [← Real.rpow_mul_natCast lp.le]; norm_num at large ⊢; exact large
  have lo : L ^ (-2 / 5 : ℝ) ≤ γ := by
    apply le_of_mul_le_mul_right _ vp
    apply le_trans _ gl
    unfold v
    rw [← Real.rpow_add lp]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have gp := (Real.rpow_pos_of_pos lp _).trans_le lo
  have hi : γ ≤ Real.pi / 4 := by
    apply le_of_mul_le_mul_right _ vp
    change γ * v ≤ 6 at gu
    linarith only [hv,gu,mul_le_mul_of_nonneg_right Real.pi_gt_three.le vp.le]
  obtain ⟨n,P,α,waste,ang,cnt⟩ := family γ lo hi
  refine ⟨γ,n,P,gl,gu,⟨{orientation 0,orientation β,orientation γ,orientation α},
    ?_,fun i => ?_⟩,waste,?_⟩
  · repeat' first | apply (Finset.card_insert_le ..).trans | apply Nat.succ_le_succ
    simp
  · have a := ang i
    simp only [mem_insert_iff,mem_singleton_iff] at a
    rcases a with e | e | e | e | e <;> simp [e]
  · have bound : γ ^ (3 / 2 : ℝ) * L ^ (3 / 10 : ℝ) ≤ 36 := by
      have a := Real.rpow_le_rpow (mul_nonneg gp.le vp.le) gu
        (by norm_num : (0 : ℝ) ≤ 3/2)
      unfold v at a
      rw [Real.mul_rpow gp.le (by positivity),← Real.rpow_mul lp.le,
        show (1 / 5 : ℝ) * (3 / 2) = 3 / 10 by norm_num] at a
      apply a.trans
      have b := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 6)
        (by norm_num : (3 / 2 : ℝ) ≤ 2)
      norm_num at b
      exact b
    have a := mul_le_mul_of_nonneg_right cnt (show 0 ≤ L ^ (3 / 10 : ℝ) by positivity)
    rw [← Real.rpow_add lp,show (6 / 5 : ℝ) + 3 / 10 = 3 / 2 by norm_num] at a
    linarith only [a,mul_le_mul_of_nonneg_left bound
      (Nat.cast_nonneg (α := ℝ) (P.tiltMultiplicity γ))]

end WastedSpace

end SquarePacking
