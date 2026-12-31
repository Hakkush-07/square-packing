module

public import SquarePacking.SquareCovering.Sharp.CoverLines
public import SquarePacking.SquareCovering.Sharp.OwnerTilt
public import SquarePacking.WastedSpace.SharpWaste.Spans.LabelSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Real angular fields and the moving-label approximation -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s a b l r C W u y σ : ℝ}
    {d : TransportDirection} {F : TransverseFlow (d.sectionVelocity (speed t L δ)) s}
    {x A : ℝ} {I : Finset ℤ} {Q : ↥I → WindowProfile}

open WindowProfile

theorem LongWindow.wide (keep : LongWindow t L δ x C d F r a b) (hx : 5 ≤ x) :
    ∀ v ∈ Icc s r, F.position v a + 3 ≤ F.position v b := by
  have one : 1 ≤ x := by linarith
  have px : 0 < x := by linarith
  have small : 1 / x ^ 11 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ one)
  have large : 5 ≤ x ^ 8 := hx.trans (le_self_pow₀ one (by norm_num))
  intro v hv
  have h := (abs_le.mp (keep.width v hv)).1
  rw [keep.length] at h
  linarith

/-- Every smoothed angle on a retained strip is real, even if a kernel
meets an overlap. Each owner in the kernel has an active inclination. -/
theorem real_long :
    ∃ A > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L δ : ℝ},
    Covers t (rect L L) → 0 ≤ L → 0 < δ → δ ≤ Real.pi / 8 →
    ∀ {s r a b x C : ℝ} {d : TransportDirection}
      {F : TransverseFlow (d.sectionVelocity (speed t L δ)) s},
      5 ≤ x → s ≤ -1 → s + 2 ≤ r → A * (1 / x ^ 11) < δ →
      LongWindow t L δ x C d F r a b →
      ∀ z ∈ sweptRegion F a b s r, tiltNorm t L δ d z = |component t L δ d z| := by
  obtain ⟨K, pk, ctrl⟩ := mass_control
  have j := variation_nonneg
  have nn : 0 ≤ angleFactor K := by unfold angleFactor; positivity
  refine ⟨angleFactor K + 1, by positivity, ?_⟩
  intro n t L δ c hl hp hs s r a b x C d F hx start time low keep z hz
  have px : 0 < x := by linarith
  have ab : a ≤ b := sub_nonneg.mp (keep.length.symm ▸ (by positivity : 0 ≤ x ^ 8))
  have zero : sectionTilt t L δ d a b s = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y _
    rw [(entry_zero t L hp hs d start y).1, norm_zero]
  have localTilt := (window_angle c hl pk.le (ctrl hl c) hp hs F ab time
    (left_mem_Icc.mpr (by linarith)) (keep.wide hx) z hz).2
  rw [zero, mul_zero, zero_add] at localTilt
  have small : angleFactor K * swept F (density t L 200 ∘ d.physical) a b s r < δ :=
    (mul_le_mul_of_nonneg_left keep.mass nn).trans_lt
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (by positivity : 0 ≤ 1 / x ^ 11)).trans_lt low)
  have im : average t L (crossCap δ) (d.physical z) = 0 := by
    apply sub_eq_zero.mp
    apply abs_nonpos_iff.mp
    apply average_close (cross_bound hp hs)
    intro y hy
    obtain ⟨i, hit, eq⟩ := owner_hit c hl y
    have h := (localTilt i ⟨y, small_disk hy, hit⟩).trans_lt small
    rw [eq] at h
    have e : (representative t L y).inclination ≤ Real.pi / 8 :=
      ((min_lt_iff.mp h).resolve_right (lt_irrefl _)).le.trans hs
    rw [raw, crossCap, ite_eq_left e, sub_zero, abs_zero]
  unfold tiltNorm component signedTilt
  simp only [Function.comp_apply, vector, im]
  exact Complex.norm_real _

def pathCost (Q : WindowProfile) (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s)
    (a : ℝ) (p : ℝ → ℝ) :=
  ∫⁻ v in Icc Q.work.first Q.work.last,
    ENNReal.ofReal |tiltNorm t L δ d (p v, v) - Q.uncut F a 0 v|

theorem moving_profile_cost {P : WindowProfile}
    (fit : P.Fits F a b s r) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (cv : Continuous (d.sectionVelocity (speed t L δ))) (nc : 0 ≤ C)
    (grad : ∀ p, ‖fderiv ℝ (component t L δ d) p‖ ≤ rate t L C d p)
    (pw : 0 < W) (mass : W ≤ 2 * P.M)
    (real : ∀ z ∈ sweptRegion F a b s r, tiltNorm t L δ d z = |component t L δ d z|)
    (hy : y ∈ Icc a b) :
    pathCost P F a (fun v => F.position v y) ≤ ENNReal.ofReal
      ((2 * W + 2) * C * swept F (density t L 200 ∘ d.physical) a b s r / W) := by
  apply le_trans _ (ENNReal.ofReal_le_ofReal ((le_div_iff₀' pw).mpr
    (fit.total hp hs cv nc grad pw mass 0)))
  rw [ofReal_integral_eq_lintegral_ofReal (fit.error_cont hp).integrableOn_Icc
    (ae_of_all _ fun _ => error_pos nc)]
  refine setLIntegral_mono' measurableSet_Icc fun v hv => ENNReal.ofReal_le_ofReal ?_
  have hit : F.position v y ∈ Icc (F.position v a) (F.position v b) :=
    ⟨(F.strictMono_position v).monotone hy.1, (F.strictMono_position v).monotone hy.2⟩
  have time := fit.sub hv
  rw [real _ ⟨time, hit⟩, WindowProfile.error, patch]
  apply (abs_sub_le _ (P.rawError F a 0 v) _).trans
  rw [abs_sub_comm (P.uncut F a 0 v), rawError, sub_zero]
  exact add_le_add ((abs_abs_sub_abs_le_abs_sub ..).trans
    ((abs_sub_comm ..).trans_le (fit.mean_error hp grad time hit))) le_rfl

end SquarePacking.SquareCovering.Sharp
