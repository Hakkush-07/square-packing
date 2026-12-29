module

public import SquarePacking.Deficiency.WallReturn.Cancel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The high endpoint for either sign of the shift

The positive part for the reverse ordering is already based at the
lower point. The other ordering needs one extra change of variables. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallReturn

open WastedSpace.SharpWaste

open Spans PhysicalWindows

variable {ι : Type} {tile : ι → UnitSquare} {δ l : ℝ} {F : Flows tile δ l}
    {d : TransportDirection} {h y t a c A cap : ℝ} {f : Point → ℝ}

def heights (a c h : ℝ) (i : ℕ) := Icc (a - (i + 1) * h) (c + (i + 1) * h)

theorem nested (a c : ℝ) (nh : 0 ≤ h) : Monotone (heights a c h) := by
  intro i j le
  have b : (i : ℝ) ≤ j := by exact_mod_cast le
  exact Icc_subset_Icc (by nlinarith) (by nlinarith)

private theorem extend (nh : 0 ≤ h) {i : ℕ} {x : ℝ} (hx : x ∈ heights a c h i) :
    x + h ∈ heights a c h (i + 1) ∧ x + -h ∈ heights a c h (i + 1) := by
  unfold heights at *
  simp only [Nat.cast_add,Nat.cast_one,mem_Icc] at *
  constructor <;> constructor <;> linarith

theorem signs
    (hv : ContDiff ℝ 1 (d.sectionVelocity (capVelocity tile δ)))
    (na : 0 ≤ A) (speed : ∀ p, |d.sectionVelocity (capVelocity tile δ) p| ≤ A)
    (mf : Measurable f) (range : ∀ z, f z ∈ Icc 0 cap)
    (fin : (∫⁻ z, ENNReal.ofReal (f z)) ≠ ∞)
    (nh : 0 ≤ h) (n : ℕ) (y t a c : ℝ) :
    let B := heights a c h n
    let g := f ∘ advance F d h
    let D := (∫⁻ z in Icc y t ×ˢ B, change f g z) + fee F d h A cap B
    (n : ℝ≥0∞) * (2 * ∫⁻ z in Icc y t ×ˢ heights a c h 0, up f g z) ≤
      n * D + ∫⁻ z, ENNReal.ofReal (f z) ∧
    (n : ℝ≥0∞) * (2 * ∫⁻ z in Icc y t ×ˢ heights a c h 0, up g f z) ≤
      n * D + ∫⁻ z, ENNReal.ofReal (f z) := by
  intro B g D
  have mg : Measurable g := mf.comp (continuous_advance hv h).measurable
  have mono : Monotone (fun i => Icc y t ×ˢ heights a c h i) :=
    fun _ _ le => prod_mono Subset.rfl (nested a c nh le)
  have neg : fee F d (-h) A cap B = fee F d h A cap B := by simp [fee,flux]
  apply cancel (err := fee F d h A cap B) mf mg (fun z => (range z).1)
    (fun z => (range _).1) fin mono
  · intro i hi
    exact transfer hv na speed mf.ennreal_ofReal (fun z => ENNReal.ofReal_le_ofReal (range z).2)
      measurableSet_Icc measurableSet_Icc (nested a c nh hi.le) (fun _ hx => (extend nh hx).1)
  intro i hi
  have k := transfer (F := F) (y := y) (t := t) (h := -h) (B := B) (J := heights a c h (i + 1))
    hv na speed mg.ennreal_ofReal (fun z => ENNReal.ofReal_le_ofReal (range _).2)
    measurableSet_Icc measurableSet_Icc (nested a c nh hi.le) (fun _ hx => (extend nh hx).2)
  have eq (z) : g (advance F d (-h) z) = f z := by
    have v := undo F d (-h) z
    rw [neg_neg] at v
    exact congrArg f v
  simp only [eq,neg] at k
  exact k

/-- Write this with the factor 2 on the left so that the W13
normalization contributes the other factor of two. -/
theorem high_end
    (hv : ContDiff ℝ 1 (d.sectionVelocity (capVelocity tile δ)))
    (na : 0 ≤ A) (speed : ∀ p, |d.sectionVelocity (capVelocity tile δ) p| ≤ A)
    (mf : Measurable f) (range : ∀ z, f z ∈ Icc 0 cap)
    (fin : (∫⁻ z, ENNReal.ofReal (f z)) ≠ ∞)
    (h : ℝ) (n : ℕ) (y t a c : ℝ) :
    let B := heights a c |h| n
    let g := f ∘ advance F d |h|
    let D := (∫⁻ z in Icc y t ×ˢ B, change f g z) + 3 * fee F d |h| A cap B
    (n : ℝ≥0∞) * (2 * ∫⁻ z in Icc y t ×ˢ Icc a c, up (f ∘ advance F d (-h)) f z) ≤
      n * D + ∫⁻ z, ENNReal.ofReal (f z) := by
  intro B g D
  have cmp := signs (F := F) hv na speed mf range fin (abs_nonneg h) n y t a c
  have sub : Icc a c ⊆ heights a c |h| 0 := by
    simp only [heights,Nat.cast_zero,zero_add,one_mul]
    exact Icc_subset_Icc (sub_le_self _ (abs_nonneg _)) (le_add_of_nonneg_right (abs_nonneg _))
  let m := fee F d |h| A cap B
  have k : (∫⁻ z in Icc y t ×ˢ Icc a c, up (f ∘ advance F d (-h)) f z) ≤
      (∫⁻ z in Icc y t ×ˢ heights a c |h| 0,
        (if 0 ≤ h then up f g else up g f) z) + m := by
    split
    · rename_i pos
      have mg : Measurable g := mf.comp (continuous_advance hv _).measurable
      have mu : Measurable (up f g) := ((mg.sub mf).max measurable_const).ennreal_ofReal
      have bd (z) : up f g z ≤ ENNReal.ofReal cap := ENNReal.ofReal_le_ofReal
        (max_le ((sub_le_self _ (range z).1).trans (range _).2)
          ((range z).1.trans (range z).2))
      have hop (x) (hx : x ∈ Icc a c) : x + -h ∈ heights a c |h| 0 := by
        simp only [heights,Nat.cast_zero,zero_add,one_mul,abs_of_nonneg pos]
        exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
      have move := transfer (F := F) (y := y) (t := t) hv na speed mu bd measurableSet_Icc
        measurableSet_Icc (sub.trans (nested a c (abs_nonneg h) (Nat.zero_le n))) hop
      have eq (z) : up f g (advance F d (-h) z) = up (f ∘ advance F d (-h)) f z := by
        have v := undo F d (-h) z
        rw [neg_neg] at v
        simp only [up,g,Function.comp_apply,abs_of_nonneg pos,v]
      simp_rw [eq] at move
      have fee_eq : fee F d (-h) A cap (heights a c |h| n) = m := by simp [m,B,fee,flux]
      rw [fee_eq] at move
      exact move
    rename_i neg
    have eq : f ∘ advance F d (-h) = g := by simp [g,abs_of_neg (lt_of_not_ge neg)]
    rw [eq]
    exact (lintegral_mono_set (prod_mono Subset.rfl sub)).trans le_self_add
  have sign := show (n : ℝ≥0∞) * (2 * ∫⁻ z in Icc y t ×ˢ heights a c |h| 0,
      (if 0 ≤ h then up f g else up g f) z) ≤
      n * ((∫⁻ z in Icc y t ×ˢ B, change f g z) + m) + ∫⁻ z, ENNReal.ofReal (f z) from by
    split
    · exact cmp.1
    exact cmp.2
  apply (mul_le_mul_right (mul_le_mul_right k 2) (n : ℝ≥0∞)).trans
  rw [mul_add,mul_add]
  apply (add_le_add sign le_rfl).trans_eq
  unfold D m
  ring

end SquarePacking.Deficiency.WallReturn
