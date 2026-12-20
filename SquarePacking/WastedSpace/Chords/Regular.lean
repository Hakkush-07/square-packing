module

public import SquarePacking.WastedSpace.Chords.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finding long parallel chords

The line budget excludes lines with too much missing length and lines
meeting a second orientation. The labels near the two transverse walls
are discarded to make every remaining chord cross the whole board.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Chords

variable {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L)

/-- A single exceptional orientation θ, with all others separated from zero. -/
def separated (θ b : ℝ) : Prop :=
  ∀ i, aligned (P.tile i) θ ∨ b ≤ (P.tile i).inclination

theorem small_cos {θ : ℝ} (hθ : |θ| ≤ 1 / 1024) : 1 / 2 ≤ Real.cos θ := by
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := θ),sq_abs θ,abs_nonneg θ]

theorem small_tan {θ : ℝ} (hθ : |θ| ≤ 1 / 1024) : |Real.tan θ| ≤ 1 / 100 := by
  have hc := small_cos hθ
  rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos (by linarith : 0 < Real.cos θ)]
  exact (div_le_iff₀ (by linarith : 0 < Real.cos θ)).mpr
    (by linarith [Real.abs_sin_le_abs (x := θ)])

def regular (θ v y : ℝ) : Prop :=
  (∀ x ∈ Icc 0 L, shear (Real.tan θ) (x, y) ∈ rect L L) ∧ gap P (Real.tan θ) y < v ∧
  ∀ i, (cut (P.tile i).openTile (Real.tan θ) y).Nonempty → aligned (P.tile i) θ

/-- Outside a small set of transverse labels, every chord is regular. -/
theorem many_regular :
    ∃ d > (0 : ℝ), ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L) {θ b v : ℝ},
      0 < L → 0 < b → 0 < v → |θ| ≤ 1 / 1024 → separated P θ b →
      P.waste ≤ d * b * L → P.waste ≤ d * v * L →
      ∃ U : Set ℝ, MeasurableSet U ∧ 9 / 10 * L ≤ volume.real U ∧
        ∀ y ∈ U, regular P θ v y := by
  obtain ⟨C,hC,proj⟩ := exists_projection
  let d := 1 / (100 * (1+C))
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd,?_⟩
  intro L n P θ b v hl hb hv hθ sep small short
  let t := Real.tan θ
  have ht : |t| ≤ 1 / 100 := small_tan hθ
  obtain ⟨H,mH,iH,hH,hit,budget⟩ := proj P hl.le t (by linarith)
  obtain ⟨mg,ig,eg⟩ := gap_budget P hl.le t
  let D (y : ℝ) := gap P t y / v + H y / b
  have mD : Measurable D := (mg.div_const _).add (mH.div_const _)
  have iD : Integrable D := (ig.div_const _).add (iH.div_const _)
  have g0 (y) : 0 ≤ gap P t y := measureReal_nonneg
  have nn (y) : 0 ≤ D y := add_nonneg (div_nonneg (g0 _) hv.le) (div_nonneg (hH _) hb.le)
  have bd : (∫ y, D y) ≤ L / 100 := by
    unfold D
    rw [integral_add (ig.div_const _) (iH.div_const _),integral_div,integral_div,eg]
    have eq : d * L + C * d * L = L / 100 := by unfold d; field_simp
    refine (add_le_add ?_ ?_).trans_eq eq
    · exact (div_le_iff₀ hv).mpr (by linarith)
    · exact (div_le_iff₀ hb).mpr (by linarith [mul_le_mul_of_nonneg_left small hC.le])
  let J := Icc (L / 100) (L - L / 100)
  let bad := {y | 1 ≤ D y}
  have m : MeasurableSet bad := measurableSet_le measurable_const mD
  have fin : volume J ≠ ⊤ := measure_Icc_lt_top.ne
  refine ⟨J \ (J ∩ bad), measurableSet_Icc.diff (measurableSet_Icc.inter m), ?_,?_⟩
  · rw [measureReal_sdiff inter_subset_left (measurableSet_Icc.inter m) fin]
    have bnd : volume.real (J ∩ bad) ≤ L / 100 := by
      have u := setIntegral_mono_on (s := J ∩ bad) (integrableOn_const
        ((measure_mono inter_subset_left).trans_lt fin.lt_top).ne) iD.integrableOn
        (measurableSet_Icc.inter m) (fun y hy => show 1 ≤ D y from hy.2)
      rw [setIntegral_const, smul_eq_mul, mul_one] at u
      exact u.trans ((setIntegral_le_integral iD (Filter.Eventually.of_forall nn)).trans bd)
    unfold J at *
    rw [Real.volume_real_Icc, max_eq_left (by linarith)]
    linarith
  · rintro y ⟨hy,h⟩
    have dy : D y < 1 := lt_of_not_ge fun he => h ⟨hy,he⟩
    have g := (lt_of_le_of_lt (le_add_of_nonneg_right
      (div_nonneg (hH y) hb.le)) dy)
    have s := (lt_of_le_of_lt (le_add_of_nonneg_left
      (div_nonneg (g0 y) hv.le)) dy)
    refine ⟨?_,(div_lt_one hv).mp g,fun i hi => (sep i).resolve_right fun big =>
      (not_le_of_gt ((div_lt_one hb).mp s)) (big.trans (hit i y hi))⟩
    intro x hx
    have a := abs_le.mp ht
    refine ⟨hx,?_,?_⟩
    · change 0 ≤ t*x + y
      linarith [mul_le_mul_of_nonneg_right a.1 hx.1,hx.2,hy.1]
    · change t*x + y ≤ L
      linarith [mul_le_mul_of_nonneg_right a.2 hx.1,hx.2,hy.2]

end SquarePacking.WastedSpace.Chords
