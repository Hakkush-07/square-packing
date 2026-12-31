module

public import SquarePacking.SquareCovering.Sharp.OneColumn
public import SquarePacking.SquareCovering.Sharp.SamplePairs
public import SquarePacking.WastedSpace.SharpWaste.Spans.WrapIntegral
public import SquarePacking.WastedSpace.SharpWaste.Spans.SpanGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exterior reference phases and a common peak cutoff for horizontal trajectories -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Spans
open scoped Interval

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s r a b x u y H p J E T η A ε σ Δ ρ : ℝ}
    {F : TransverseFlow (TransportDirection.horizontal.sectionVelocity (speed t L δ)) s}
    {D : ℝ → ℝ} {S : Set ℝ} {w : ℝ → ℝ} {right : Bool}

def exteriorPhase (L : ℝ) (right : Bool) := if right then gridPhase L else 1

structure OuterEnd (t : Fin n → UnitSquare) (L b : ℝ) (right : Bool) : Prop where
  range : if right then b ∈ Icc (L + 5) (L + 10) else b ∈ Icc (-10) (-5)
  phase : ∀ᵐ y : ℝ, y ∈ Ioo 0 L →
    fullPhase .horizontal (complete t L) (y, b) = exteriorPhase L right

/-- Choose both terminal sections before any trajectory or column. -/
theorem outer_ends (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L) :
    ∃ ends : Bool → ℝ, ∀ right, OuterEnd t L (ends right) right := by
  have both (right : Bool) : ∃ b, OuterEnd t L b right := by
    let I := if right then Icc (L + 5) (L + 10) else Icc (-10 : ℝ) (-5)
    have big : volume I ≠ 0 := by
      unfold I
      split <;> rw [Real.volume_Icc] <;> exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    obtain ⟨b, hb, h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae big
      (ae_restrict_of_ae (exterior_phases c hl opt .horizontal))
    refine ⟨b, by cases right <;> exact hb, ?_⟩
    filter_upwards [h] with y phase
    intro hy
    cases right
    · change b ∈ Icc (-10 : ℝ) (-5) at hb
      rw [phase.1 (by linarith [hb.2])]
      simp [entering, exteriorPhase, not_lt.mpr hy.1.le]
    · change b ∈ Icc (L + 5) (L + 10) at hb
      rw [phase.2 (by linarith [hb.1])]
      simp [leaving, exteriorPhase, hy.2]
  exact Classical.axiomOfChoice both

theorem OuterEnd.sub (out : OuterEnd t L b right) (ha : a ∈ Icc 0 L) :
    uIcc a b ⊆ Icc (-10) (L + 10) := by
  have h := out.range
  apply uIcc_subset_Icc ⟨by linarith [ha.1], by linarith [ha.2]⟩
  split at h <;> constructor <;> linarith [ha.1, ha.2, h.1, h.2]

theorem OuterEnd.integral (out : OuterEnd t L b right) (ha : a ∈ Icc 0 L)
    (g : ℝ → ℝ) : (∫ v in a..b, g v) = directed right (∫ v in uIcc a b, g v) := by
  have h := out.range
  cases right with
  | false =>
    change b ∈ Icc (-10 : ℝ) (-5) at h
    have ba : b ≤ a := by linarith [ha.1, h.2]
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ba, uIcc_of_ge ba,
      integral_Icc_eq_integral_Ioc]
    rfl
  | true =>
    change b ∈ Icc (L + 5) (L + 10) at h
    have ab : a ≤ b := by linarith [ha.2, h.1]
    rw [intervalIntegral.integral_of_le ab, uIcc_of_le ab, integral_Icc_eq_integral_Ioc]
    rfl

theorem null_move {v : Point → ℝ} {G : TransverseFlow v s} (cv : ContDiff ℝ 1 v)
    {V : Set ℝ} (null : volume V = 0) (a b : ℝ) : volume (move G a b '' V) = 0 := by
  have eq : move G a b = (rebase G a).position b := rfl
  rw [eq]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (fun z _ => ((rebase G a).hasDerivAt_position cv b z).differentiableAt.differentiableWithinAt)
    null

def EndMatch (F : TransverseFlow (TransportDirection.horizontal.sectionVelocity
    (speed t L δ)) s) (a b : ℝ) (right : Bool) (y : ℝ) :=
  fullPhase .horizontal (complete t L) (move F a b y, b) = exteriorPhase L right

theorem OuterEnd.match_ae (out : OuterEnd t L b right)
    (cv : ContDiff ℝ 1 (TransportDirection.horizontal.sectionVelocity (speed t L δ))) (a : ℝ) :
    ∀ᵐ y : ℝ, move F a b y ∈ Ioo 0 L → EndMatch F a b right y := by
  have n := null_move (G := F) cv (ae_iff.mp out.phase) b a
  apply ae_iff.mpr
  apply measure_mono_null _ n
  intro y h
  refine ⟨move F a b y, h, ?_⟩
  simp only [move, F.label_position]
  exact F.position_label (y, a)

end SquarePacking.SquareCovering.Sharp
