module

public import SquarePacking.CubePacking.Seventeen.FaceTest.Exclude
public import SquarePacking.CubePacking.Seventeen.FaceTest.Verified

/-! # The two other columns cannot violate the nearer chord -/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.FaceTest

open TwentyTwo Transverse

noncomputable section
open Nineteen Patch

variable (r : Rotation)

def limit := 9 / 10 - (|r.x 0| + |r.x 1| + |r.x 2|) / 2

theorem base {u : ℝ} (hu : |u| ≤ 2 / 5) (hw : |u| ≤ limit r) :
    r.B * |u| + r.A / 10 ≤ r.gap := by
  by_contra! he
  apply exclude r ⟨abs_nonneg _, hu⟩ (y := 0) ⟨le_rfl, by norm_num⟩ (fun _ => hw) checked0
  · norm_num [far, bit, distance, signOf]
    linarith only [he]
  · simp

private theorem choices (k l : Bool) :
    (∃ t, check ⟨false,false,false,k,l⟩ t root) ∧
    (∃ t, check ⟨false,true,false,k,l⟩ t root) ∧
    (∃ t, check ⟨false,false,true,k,l⟩ t root) := by
  cases k <;> cases l
  · exact ⟨checked4,checked8,checked12⟩
  · exact ⟨checked3,checked7,checked11⟩
  · exact ⟨checked2,checked6,checked10⟩
  · exact ⟨checked1,checked5,checked9⟩

theorem pair {u y : ℝ} (hu : |u| ≤ 2 / 5) (hw : |u| ≤ limit r ∨ |u| ≤ 1 / 5)
    (hy : y ∈ Set.Icc (0 : ℝ) (207 / 500)) (hf : r.gap < r.B * u + r.A * (207 / 500 - y))
    (k : Bool) :
    let j : Axis := if k then 1 else 2
    |r.y j * u - r.x j * y| ≤ gap r k := by
  intro j
  by_contra! hh
  obtain ⟨l, hl⟩ : ∃ l : Bool, gap r k < signOf l * (r.y j * u - r.x j * y) := by
    rcases lt_abs.mp hh with hh | hh
    · exact ⟨true, by simpa [signOf]⟩
    · exact ⟨false, by simp only [signOf,Bool.false_eq_true,↓reduceIte,neg_one_mul]; linarith⟩
  obtain ⟨a,b,c⟩ := choices k l
  have test (m n : Bool) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (2 / 5))
      (hw : n = false → t ≤ limit r) (h : distance ⟨false,m,n,k,l⟩ t = u)
      (cert : ∃ p, check ⟨false,m,n,k,l⟩ p root) : False := by
    apply exclude r ht hy hw cert
    · simp only [far, h, bit, Bool.false_eq_true, ↓reduceIte, Bool.not_false, mul_zero,
        sub_zero, one_mul]
      exact sub_pos.mpr hf
    · intro _
      simp only [near,h,Branch.index]
      exact sub_pos.mpr hl
  rcases hw with hw | hw
  · rcases le_total 0 u with g | g
    · rw [abs_of_nonneg g] at hw hu
      exact test _ _ u ⟨g,hu⟩ (fun _ => hw) (by simp [distance,signOf,bit]) a
    · rw [abs_of_nonpos g] at hw hu
      exact test _ _ (-u) ⟨neg_nonneg.mpr g,hu⟩ (fun _ => hw) (by simp [distance,signOf,bit]) b
  · rw [abs_le] at hw
    exact test _ _ (u+1/5) (by constructor <;> linarith) (by simp)
      (by simp [distance,signOf,bit]) c

end

end SquarePacking.CubePacking.Seventeen.FaceTest
