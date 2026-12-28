module

public import SquarePacking.WastedSpace.SharpWaste.SelectedSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The comparison field on a working interval

Use the measured mass of the translated weight for normalization.
The radius of its support may be smaller than the launch width,
so no smoothed value outside a moving wall is needed.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

def comparison (K s τ P : ℝ) := min K (max (|s| - τ - max (P - τ) 0) 0)

theorem comparison_cap {K : ℝ} (hk : 0 ≤ K) (s τ P : ℝ) :
    comparison K s τ P ∈ Icc 0 K :=
  ⟨le_min hk (le_max_right ..), min_le_left ..⟩

theorem comparison_lipschitz (K s τ P Q : ℝ) :
    |comparison K s τ P - comparison K s τ Q| ≤ |P - Q| := by
  apply (abs_min_sub_min_le_max ..).trans
  refine max_le (by rw [sub_self, abs_zero]; exact abs_nonneg _) ?_
  apply (abs_max_sub_max_le_abs ..).trans
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact (abs_max_sub_max_le_abs ..).trans_eq (by rw [sub_sub_sub_cancel_right])

theorem comparison_upper (K s τ L : ℝ) : comparison K s τ |L - s| ≤ |L| := by
  apply (min_le_right ..).trans
  refine max_le ?_ (abs_nonneg _)
  have h := abs_sub_abs_le_abs_sub s L
  rw [abs_sub_comm s L] at h
  linarith [le_max_left (|L - s| - τ) 0]

theorem comparison_lower {K s τ L g : ℝ} (ht : 0 ≤ τ) (hg : g ≤ K) :
    g - |g - abs s| - τ - |L - s| ≤ comparison K s τ |L - s| := by
  apply le_min
  · linarith [abs_nonneg (g - |s|), abs_nonneg (L - s)]
  apply le_trans _ (le_max_left ..)
  have h : max (|L - s| - τ) 0 ≤ |L - s| := max_le (by linarith) (abs_nonneg _)
  linarith [le_abs_self (g - |s|)]

/-- Here d bounds the support, and M is the mass ml in the window formula. -/
structure SectionWeight (w : ℝ → ℝ) (d M : ℝ) : Prop where
  cont : Continuous w
  bound : ∀ x ∈ Icc 0 d, w x ∈ Icc 0 1
  pos : 0 < M
  mass : (∫ x in Icc 0 d, w x) = M

def weightedMean (w : ℝ → ℝ) (d M : ℝ) (f : ℝ → ℝ) :=
  (∫ x in Icc 0 d, w x * f x) / M

variable {w f : ℝ → ℝ} {d M : ℝ}

theorem SectionWeight.error (hw : SectionWeight w d M) (cf : Continuous f)
    {s ε : ℝ} (b : ∀ x ∈ Icc 0 d, |f x - s| ≤ ε) :
    |weightedMean w d M f - s| ≤ ε := by
  have eq : weightedMean w d M f - s = (∫ x in Icc 0 d, w x * (f x - s)) / M := by
    simp_rw [mul_sub]
    rw [integral_sub (f := fun x => w x * f x) (g := fun x => w x * s)
      (hw.cont.mul cf).integrableOn_Icc
      (hw.cont.mul continuous_const).integrableOn_Icc, integral_mul_const, hw.mass, weightedMean,
      sub_div, mul_div_cancel_left₀ _ hw.pos.ne']
  rw [eq, abs_div, abs_of_pos hw.pos, div_le_iff₀ hw.pos, mul_comm ε, ← hw.mass,
    ← integral_mul_const]
  apply abs_integral_le_integral_abs.trans
  apply setIntegral_mono_on (hw.cont.mul (cf.sub continuous_const)).abs.integrableOn_Icc
    (hw.cont.mul continuous_const).integrableOn_Icc measurableSet_Icc
  intro x hx
  simp only [Pi.mul_apply, Pi.sub_apply]
  rw [abs_mul, abs_of_nonneg (hw.bound x hx).1]
  exact mul_le_mul_of_nonneg_left (b x hx) (hw.bound x hx).1

theorem eligible_comparison {ι : Type} {tile : ι → UnitSquare} {δ R α e K τ a s : ℝ} {z : Point}
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hw : SectionWeight w d M) (fit : ShortFit tile δ R α e z)
    (sub : ∀ x ∈ Icc 0 d, a + x ∈ rowSpan z.1 R) (ht : 0 ≤ τ) (hg : ‖capField tile δ z‖ ≤ K) :
    let L := weightedMean w d M (fun x => signedField tile δ (a + x, z.2))
    let D := |signedField tile δ z - s|
    |L - s| ≤ α * e + D ∧
    ‖capField tile δ z‖ - (3 * α * e + 2 * D + τ) ≤ comparison K s τ |L - s| := by
  intro L D
  let t := signedField tile δ z
  have c : Continuous (fun x => signedField tile δ (a + x, z.2)) :=
    (contDiff_signedField tile hd hp).continuous.comp
      ((continuous_const.add continuous_id').prodMk continuous_const)
  have avg : |L - t| ≤ α * e := hw.error c fun _ hx => fit.component (sub _ hx)
  have near : |L - s| ≤ α * e + D :=
    (abs_sub_le L t s).trans (add_le_add avg le_rfl)
  refine ⟨near, le_trans ?_ (comparison_lower ht hg)⟩
  have gap := (abs_sub_le ‖capField tile δ z‖ |t| |s|).trans
    (add_le_add fit.1 (abs_abs_sub_abs_le_abs_sub t s))
  unfold D at *
  unfold t at gap
  linarith only [gap, near]

end SquarePacking.WastedSpace.SharpWaste
