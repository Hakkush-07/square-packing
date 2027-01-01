module

public import SquarePacking.Deficiency.WallAllocation.Passages
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The same ordered section for both sets of caps

Apply the low test on its physical axis, leaving the primitive
in the perpendicular axis. This keeps the two signs independent
of the original orientation of the grid. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallAllocation

open WastedSpace.SharpWaste

open Spans Charging Sampling Ordered OrderedCover StripCover PhysicalWindows

variable {n k : ℕ} (P : Packing (Fin n) k k)

def phase : TransportDirection → ℝ → ℝ → ℝ
  | .horizontal => rowLift P
  | .vertical => columnLift P

def testLine : TransportDirection → OrderedCover.Line
  | .horizontal => rowTest P
  | .vertical => columnTest P

theorem measurable_phase (dir : TransportDirection) (z : ℝ) : Measurable (phase P dir z) := by
  cases dir
  · exact columnLift_measurable P z
  · exact rowLift_measurable P z

theorem phase_eq (dir : TransportDirection) (z x : ℝ) :
    gridPhase (phase P dir z x) = phaseSection P.pinwheelCompletion (across dir) z x := by
  cases dir
  · exact columnLift_phase P z x
  · exact rowLift_phase P z x

theorem test_eq (dir : TransportDirection) (δ ν z : ℝ) (f : ℝ → ℝ) (l r : ℕ) :
    testLine P dir δ ν z f l r =
      ∫ x in (l : ℝ)..r, min (magnitude P.pinwheelCompletion δ dir (z, x)) ν *
        f (phase P dir z x) := by
  cases dir <;> rfl

/-- If O1 and W17 apply at the chosen height, the low price p
and the same split work for every test and both signs. -/
theorem height_tests {δ ν W p H ε τ z : ℝ} {dir : TransportDirection}
    {I : Finset ℤ} {Q : ↥I → Tube P.pinwheelCompletion δ} {R : ↥I → Work}
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (pw : 0 < W)
    (np : 0 ≤ p) (nv : 0 ≤ ν) (nh : 0 ≤ H)
    {i : ↥I} (basic : (Q i).Basic) (zero : (Q i).slope = 0)
    (span : Icc (-5 : ℝ) (k + 5) ⊆ Icc (R i).first (R i).last)
    (mem : z ∈ labels W i)
    (cost : ticket Q R W ν (-5) (k + 5) z ≤ ENNReal.ofReal (2 * p))
    (loss : pathLoss (magnitude P.pinwheelCompletion δ dir) (Q i) (R i) (fun _ => z) ≤
      ENNReal.ofReal H)
    {j : ℕ} (jk : j ≤ k)
    (pass : ∀ f : ℝ → ℝ, Test f 1 (2 / ε) →
      (∫ a in (0 : ℝ)..1, f a) - τ ≤
        min (testLine P dir δ ν z f 0 j) (testLine P dir δ ν z f j k)) :
    let μ := volume.restrict (Ioc (0 : ℝ) k)
    Coverage (μ.restrict (Iic (j : ℝ))) (phase P dir z) ε (τ + H) p ∧
    Coverage (μ.restrict (Iic (j : ℝ))ᶜ) (phase P dir z) ε (τ + H) p := by
  let g := magnitude P.pinwheelCompletion δ dir
  have inside : Icc (0 : ℝ) k ⊆ Icc (-5 : ℝ) (k + 5) :=
    Icc_subset_Icc (by norm_num) (by linarith)
  apply two_passages (g := fun x => g (z, x)) jk (measurable_phase P dir z)
    (fun _ => norm_nonneg _) np nv nh
  · apply le_trans _ ((lintegral_mono_set (inside.trans span)).trans loss)
    apply setLIntegral_mono' measurableSet_Icc
    intro x hx
    have le := low_peak (Nat.cast_nonneg k) hp hs pw nv np basic zero mem cost (inside hx)
    apply ENNReal.ofReal_le_ofReal
    have a := le_abs_self (g (z, x) - uncut (Q i) (R i) x)
    rcases min_le_iff.mp le with left | right
    · exact (sub_le_sub (min_le_left _ _) left).trans a
    · exact (sub_nonpos.mpr ((min_le_right _ _).trans right)).trans (abs_nonneg _)
  · intro f test
    simpa only [test_eq, Nat.cast_zero] using pass f test

/-- Take the O1 exclusion, the W17 exclusion and any other
restrictions on the numerical label before choosing a mesh. -/
theorem common_height {height : ℕ} {l r W U Y e α β K J A ρ ξ D b γ p H E ε η τ : ℝ}
    {dir : TransportDirection} {I : Finset ℤ} (pE : 0 < E)
    (hs : E ^ (-1 / 12 : ℝ) ≤ Real.pi / 8) (pw : 0 < W) (sg : γ ≤ 1 / 10)
    (nf : 0 ≤ ξ) (np : 0 ≤ p) (nh : 0 ≤ H)
    (pass : PassagesOn (testLine P dir) k height E η τ 1 (2 / ε)) :
    let δ := E ^ (-1 / 12 : ℝ)
    let ν := E ^ (-5 / 6 : ℝ)
    let tile := P.pinwheelCompletion
    ∀ {F : TransverseFlow (dir.sectionVelocity (capVelocity tile δ)) l}
      {Q : ↥I → Tube tile δ} {R : ↥I → Work},
    Grid F r W U Y e α β K J A ρ ξ D b γ I Q →
    (∀ i, Icc (-5 : ℝ) (k + 5) ⊆ Icc (R i).first (R i).last) →
    ∀ {G S : Set ℝ}, MeasurableSet G → G ⊆ S → G ⊆ Icc (0 : ℝ) height →
    (∀ z ∈ G, ∃ i : ↥I, z ∈ labels W i ∧
      pathLoss (magnitude tile δ dir) (Q i) (R i) (fun _ => z) ≤ ENNReal.ofReal H) →
    low Q R W ν (-5) (k + 5) S +
        2 * ENNReal.ofReal (2 * ξ * ((diskArea 200).toReal * P.waste)) <
      ENNReal.ofReal (2 * p) * (volume G - ENNReal.ofReal (η * height)) →
    let μ := volume.restrict (Ioc (0 : ℝ) k)
    ∃ z ∈ G, ∃ j ≤ k, Coverage (μ.restrict (Iic (j : ℝ))) (phase P dir z) ε (τ + H) p ∧
      Coverage (μ.restrict (Iic (j : ℝ))ᶜ) (phase P dir z) ε (τ + H) p := by
  intro δ ν tile F Q R grid span G S mg sub board good room μ
  obtain ⟨Z, mz, vol, ok⟩ := pass
  have width : volume G - ENNReal.ofReal (η * height) ≤ volume (G \ Z) := by
    apply tsub_le_iff_right.mpr
    rw [← measure_inter_add_sdiff G mz, add_comm]
    exact add_le_add le_rfl ((measure_mono inter_subset_right).trans vol)
  obtain ⟨z, ⟨hz, out⟩, cost⟩ := select_height (mg.diff mz) (sdiff_subset.trans sub)
    (low_integral R grid (Nat.cast_nonneg _) pw sg nf ν (-5) (k + 5) S)
    (room.trans_le (mul_le_mul_right width _))
  obtain ⟨i, mem, loss⟩ := good z hz
  obtain ⟨j, jk, tests⟩ := ok z (board hz) out
  exact ⟨z, hz, j, jk, height_tests P (Real.rpow_pos_of_pos pE _) hs pw np
    (Real.rpow_pos_of_pos pE _).le nh (grid.tube i).scaled.toBasic (grid.tube i).slope
    (span i) mem cost loss jk tests⟩

end SquarePacking.Deficiency.WallAllocation
