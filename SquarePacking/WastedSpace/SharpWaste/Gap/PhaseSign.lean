module

public import SquarePacking.WastedSpace.SharpWaste.Gap.SourceArea
public import SquarePacking.WastedSpace.SharpWaste.Gap.Clocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Identifying the signed high orientation of the sampled clock -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real FourAngles

variable {n : ℕ} {L x a γ p δ σ : ℝ} {P : Packing (Fin n) L L}

theorem ClockBoard.cut {r q B u b : ℝ} {positive : Bool}
    (board : ClockBoard P δ p x a r q B u b positive) :
    1 / (rootScale L) ^ 2 ≤ δ ∧ δ ≤ slopeCutoffAngle := by
  obtain ⟨_,_,_,_,_,_,_,_,_,pack⟩ := board.2.2.1
  exact cap_from_bundle pack

/-- Fix the high sign on the whole board, independently of the sampled
clock. Every clock with the stated size bound reads this same inclination. -/
theorem phase_angles {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    ∃ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      let L := (k : ℝ) + r
      let x := rootScale L
      let a := optimizer r
      ∀ {n : ℕ} (P : Packing (Fin n) L L), P.UsesAtMost 3 →
      P.waste ≤ (coefficientAt r + ε) * L ^ (3 / 5 : ℝ) →
      ∃ γ : ℝ, ∀ {δ p q B u b : ℝ} {positive : Bool},
      ClockBoard P δ p x a r q B u b positive → 4 * p ≤ 1 / x ^ 2 →
        |γ| = p ∧ PhaseAngles P δ (4 * a / x ^ 12) γ := by
  let a := optimizer r
  let c := √(2 * a)
  have pa : 0 < a := optimizer_pos hu
  have pc : 0 < c := by unfold c; positivity
  obtain ⟨ε,pe,run⟩ := three_orientation_sharp_tilts hr hu (half_pos pc)
  refine ⟨ε,pe,?_⟩
  filter_upwards [run,(root_grows hr).eventually (eventually_ge_atTop 1),
    (root_grows hr).eventually (eventually_ge_atTop (8 * a / c))] with k sharp hx big
  intro L x a' n P three waste
  obtain ⟨i,j,z,ij,jz,cover,_,_,h⟩ := sharp P three waste
  have hl : 0 < L := by unfold L; positivity
  have px : 0 < x := zero_lt_one.trans_le hx
  have wx : L ^ (1 / 5 : ℝ) = x ^ 6 := by
    unfold x rootScale
    rw [← Real.rpow_mul_natCast hl.le]
    norm_num
  rw [wx] at h
  have angle : c / 2 ≤ (P.tile z).inclination * x ^ 6 := by
    change |(P.tile z).inclination * x ^ 6 - c| < c / 2 at h
    linarith only [(abs_lt.mp h).1]
  have wide : 8 * a ≤ x ^ 6 * c :=
    (div_le_iff₀ pc).mp (big.trans (le_self_pow₀ hx (by decide : 6 ≠ 0)))
  have large : 4 * a ≤ (P.tile z).inclination * x ^ 12 := by
    linarith only [wide,mul_le_mul_of_nonneg_right angle (show 0 ≤ x ^ 6 by positivity)]
  refine ⟨(P.tile z).signedAngle,?_⟩
  intro δ p q B u b positive board small
  have read (v : Fin n) : (P.tile v).inclination * x ^ 12 ≤ 2 * a ∨
      (P.tile v).inclination = p := by
    have res := board.2.1 v
    rw [wx,← pow_mul] at res
    exact res.imp_right (fun e => mul_right_cancel₀ (by positivity : x ^ 6 ≠ 0) e)
  have eq : (P.tile z).inclination = p :=
    (read z).resolve_left (by intro small'; linarith only [small',large,pa])
  rw [UnitSquare.abs_signedAngle]
  refine ⟨eq,by positivity,?_,?_,?_⟩
  · rw [UnitSquare.abs_signedAngle]
    exact (div_le_iff₀ (by positivity)).mpr large
  · rw [UnitSquare.abs_signedAngle,eq]
    have sub : 4 * p ≤ δ := small.trans board.cut.1
    linarith only [sub,eq,(P.tile z).inclination_nonneg]
  have low (v : Fin n) (lt : (P.tile v).inclination < (P.tile z).inclination) :
      (P.tile v).inclination ≤ 4 * a / x ^ 12 / 2 := by
    have sm := (read v).resolve_right (lt.trans_eq eq).ne
    rw [le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
    linarith only [sm]
  intro v
  rcases cover v with e|e|e
  · left
    rw [Chords.same_inclination e]
    exact low i (ij.trans jz)
  · left
    rw [Chords.same_inclination e]
    exact low j jz
  right
  unfold UnitSquare.signedAngle
  rw [e]

end SquarePacking.WastedSpace.SharpWaste.Gap
