module

public import SquarePacking.WastedSpace.TiltScales.Tails.Counts
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A simultaneous construction with an absolute waste coefficient -/

@[expose] public section
noncomputable section

open Filter Set

namespace SquarePacking.WastedSpace.Tails

open Real Staircase

/-- Keep a lower count for each target at a single signed representative.
This also lets us delete tiles without needing to choose which ones. -/
theorem construction {B : Finset ℝ} (valid : Valid B) :
    ∃ c > (0 : ℝ), ∀ᶠ L in atTop, ∃ (A : Finset ℝ) (p : ℝ → ℝ),
      A.card ≤ budget B ∧ Supplies A (box L L) (L ^ 2 - 1804 * cost L) p ∧
      ∀ b ∈ B, ∃ x, threshold L b ≤ |x| ∧ |x| < π / 4 ∧
        c * cost L ^ 2 ≤ p x * threshold L b ^ (3 / 2 : ℝ) := by
  let S := B.erase (2 / 5)
  let F : ℝ := 10 * (S.card + 1 : ℝ)
  have hf : 1 ≤ F := by unfold F; linarith [Nat.cast_nonneg (α := ℝ) S.card]
  have fp := zero_lt_one.trans_le hf
  obtain ⟨K,hK,chooseAngles⟩ := assign (S := levels B) fun _ hb => valid.level hb
  have kp := zero_lt_one.trans_le hK
  refine ⟨coefficient F K, fraction fp kp,?_⟩
  filter_upwards [eventually_gt_atTop 0,chooseAngles,ready valid F K,
    large_scale.eventually (eventually_ge_atTop (4000000 * F))] with L hl chooseL ok large
  let v := scale L
  let w := v / F
  have hv : 4000000 ≤ v := by dsimp [v]; linarith
  have vp : 0 < v := by linarith
  have hw : 4000000 ≤ w := (le_div_iff₀ fp).mpr large
  have wp : 0 < w := by linarith
  have eq : F * w = v := mul_div_cancel₀ _ fp.ne'
  obtain ⟨k,β,wide,lb,ub,wrap⟩ := outer hv
  have key := (powers hl).2.2.1
  obtain ⟨f,ang⟩ := chooseL β (by rw [key]; exact (div_le_iff₀ (sq_pos_of_pos vp)).mpr lb)
    (by rw [key, ← mul_div_assoc, mul_one]; exact (le_div_iff₀ (sq_pos_of_pos vp)).mpr ub)
  let A := insert 0 ((levels B).image f)
  have zero : 0 ∈ A := Finset.mem_insert_self ..
  have mem {b} (hb : b ∈ levels B) : f b ∈ A :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hb)
  have links (b) (hb : b ∈ sources B) : f b ∈ A ∧ turn (f b) ∈ A := by
    have a : b ∈ levels B := Finset.mem_union_left _ hb
    have t : b / 2 ∈ levels B := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb)
    have e := (ang _ t).2.2 (by rwa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)])
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at e
    exact ⟨mem a,e ▸ mem t⟩
  have top : (2 / 5 : ℝ) ∈ sources B := Finset.mem_insert_self ..
  have root := (ang _ (Finset.mem_union_left _ top)).2.1 rfl
  have base := links _ top
  rw [root] at base
  have ranges (b) (hb : b ∈ B) :
      threshold L b ≤ |f b| ∧ |f b| ≤ K * threshold L b ∧ |f b| < 1 / 4000000 := by
    obtain ⟨l,u⟩ := (ang b (Finset.mem_union_left _ (Finset.mem_insert_of_mem hb))).1
    exact ⟨l,u,u.trans_lt (ok b hb).1⟩
  have parts := share (by linarith : 1 ≤ w) (q := S.card) (F := F) le_rfl
  rw [eq] at parts
  let cnt (b : ℝ) := w ^ 6 / (6 * √|f b| ^ 3)
  have bands (b) (hb : b ∈ S) : 0 ≤ cnt b ∧ ∃ M H : ℕ, (M : ℝ) ≤ w ^ 5 / 2 ∧ H ≤ k ∧
      Supplies A (box M H) (M * (H : ℝ) - 4000 * w ^ 3) (atAngle (f b) (cnt b)) := by
    obtain ⟨ne,h⟩ := Finset.mem_erase.mp hb
    obtain ⟨lo,_,sm⟩ := ranges b h
    have hp := (threshold_pos hl _).trans_le lo
    have hs : √|f b| ≤ 1 / 2000 := (sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
    have size := enough hl (show scale L = v from rfl) fp ((ok b h).2 ne) lo
    obtain ⟨i,j⟩ := links _ (Finset.mem_insert_of_mem h)
    obtain ⟨M,H,mh,hh,p⟩ := patch hw hp hs size zero i j
    exact ⟨by dsimp [cnt]; positivity,M,H,mh,by exact_mod_cast hh.trans (parts.2.1.trans wide),p⟩
  obtain ⟨p,core,nn,counts⟩ :=
    fill (A := A) zero (by positivity : 0 ≤ w ^ 5 / 2) bands (parts.1.trans wide)
  have full := wrap (A := A) zero base.1 base.2
    (core.lower (by linarith only [parts.2.2]) (le_refl p))
  have five : v ^ 5 = L := (powers hl).1
  have three : v ^ 3 = cost L := (powers hl).2.1
  rw [five,three] at full
  have card : A.card ≤ budget B :=
    (Finset.card_insert_le ..).trans (Nat.succ_le_succ Finset.card_image_le)
  refine ⟨A,_,card,full,?_⟩
  intro b hb
  obtain ⟨lo,hi,sm⟩ := ranges b hb
  refine ⟨f b,lo,by linarith [pi_gt_three],?_⟩
  rw [Pi.add_apply]
  have g := threshold_pos hl b
  by_cases h : b = 2 / 5
  · subst b
    rw [root,atAngle,ite_eq_left rfl]
    exact (base_count hl (show scale L = v from rfl) hf hK).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (nn _)) (by positivity))
  · have a := counts b (Finset.mem_erase.mpr ⟨h,hb⟩)
    have m : 0 ≤ atAngle β (v ^ 9 / 2) (f b) := by unfold atAngle; split <;> positivity
    exact (patch_count hl (show scale L = v from rfl) fp kp g (g.trans_le lo) hi).trans
      (mul_le_mul_of_nonneg_right (a.trans (le_add_of_nonneg_right m)) (by positivity))

end SquarePacking.WastedSpace.Tails
