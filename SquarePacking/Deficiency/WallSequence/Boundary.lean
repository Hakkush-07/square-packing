module

public import SquarePacking.Deficiency.WallSequence.Energy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Passing a middle cap across cells meeting a board edge -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open WastedSpace.SharpWaste
open Filter Spans WallAllocation LocalEstimates Sampling
open WallEndpoints (left right)

variable {c A T K : ℝ} {p : ℕ → Board c} {i : Fin 4} {l b : ℝ≥0∞} {h : ℕ → ℝ≥0∞}
    {m n t : ℕ} {u v : Fin m → Option (Fin n)}

private theorem excess {a b y z L ν d A : ℝ} {g : ℝ → ℝ}
    (out : ∀ t, t ≤ -1 ∨ L + 1 ≤ t → g t = 0)
    (cost : 0 ≤ ν + d * A) (inside : Icc a b ∩ Icc (-5) (L + 5) ⊆ Icc y z) :
    (∫⁻ t in Icc a b, ENNReal.ofReal (|g t| - ν - d * A)) ≤
      ∫⁻ t in Icc y z, ENNReal.ofReal (|g t| - ν - d * A) := by
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
  apply lintegral_mono
  intro t
  by_cases good : t ∈ Icc a b
  · rw [indicator_of_mem good]
    by_cases board : t ∈ Icc (-5) (L + 5)
    · rw [indicator_of_mem (inside ⟨good, board⟩)]
    have away : t ≤ -1 ∨ L + 1 ≤ t := by
      by_contra! fail
      exact board ⟨by linarith [fail.1], by linarith [fail.2]⟩
    rw [out _ away, abs_zero, ENNReal.ofReal_of_nonpos (by linarith)]
    exact zero_le
  rw [indicator_of_notMem good]
  exact zero_le

private theorem finite_term {ι : Type} [Fintype ι] {W : ℝ} (pw : 0 < W) (v : ι → ℝ≥0∞)
    (fin : (∑ a, ENNReal.ofReal W * v a) ≠ ∞) (a : ι) : v a ≠ ∞ := by
  have cell := ne_top_of_le_ne_top fin
    (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ a))
  intro hit
  rw [hit, ENNReal.mul_top (ENNReal.ofReal_pos.mpr pw).ne'] at cell
  exact cell rfl

namespace Stable

variable (s : Stable p i A T K t u v)

theorem cap_excess {M : ℝ} (a : Fin t) (j : ℕ) (x : Fin n)
    (mid : (p j).midCost i ≠ ∞) (nm : 0 ≤ M) (level : (p j).level i ((s.labels j).x x) ≤ M)
    (small : (p j).E ^ (-5 / 6 : ℝ) + (p j).d * M < (p j).E ^ (-1 / 2 : ℝ)) :
    (∫⁻ z in Icc (s.base j a) (s.base j a + (p j).radius),
      ENNReal.ofReal (|s.trace j x z| - (p j).E ^ (-5 / 6 : ℝ) - (p j).d * M)) ≤
        ENNReal.ofReal (step (p j).r * ((p j).d * (p j).radius)) := by
  let q := p j
  let axis := across (direction i)
  let t₀ := q.time axis
  let y := first t₀ (far i)
  let z := last q.k t₀ (far i)
  let W := q.E ^ (1 / 8 : ℝ)
  let ν := q.E ^ (-5 / 6 : ℝ)
  let μ := q.E ^ (-1 / 2 : ℝ)
  have pw : 0 < W := Real.rpow_pos_of_pos q.positive _
  have pe := q.positive
  have pd := q.d_pos
  have interior := (q.cut axis).interior
  have span : Icc y z ⊆ Icc (-5 : ℝ) (q.k + 5) := by
    unfold y z t₀ first last
    split <;> exact Icc_subset_Icc (by linarith [interior.1]) (by linarith [interior.2])
  obtain ⟨b, label, loss⟩ := (s.tested j x).2
  have cost : cap (q.tubes axis b) (q.jobs axis b) ν μ q.d y z ≤ M := by
    change caps (q.tubes axis) (q.jobs axis) W ν μ q.d y z _ ≤ M at level
    rw [caps, cell_eval pw _ label] at level
    exact level
  have finite : middle (q.tubes axis) (q.jobs axis) W ν μ y z ≠ ∞ := by
    have h := ENNReal.mul_ne_top mid (ENNReal.ofReal_ne_top (r := q.E))
    rw [Board.mid_eq, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr pe).ne'
      ENNReal.ofReal_ne_top] at h
    exact h
  have term : middleVariation (q.tubes axis b) (q.jobs axis b) ν μ y z ≠ ∞ :=
    finite_term pw _ finite b
  have charged := cap_loss (a := y) (R := z - y) (z := (s.labels j).x x) axis
    ((q.grid axis).tube b).scaled.toBasic pd term cost small
    (by rw [add_sub_cancel]) (span.trans (q.span axis b))
  rw [add_sub_cancel] at charged
  obtain ⟨_, reg⟩ := s.regular j x
  have inside := (s.sample j).inside _ ((s.labels j).cells a).property
  apply le_trans _ (charged.trans loss)
  exact excess reg.outside (add_nonneg (Real.rpow_nonneg pe.le _) (mul_nonneg pd.le nm))
    (fun r hx => (inside r hx.1).2 hx.2)

end Stable

end SquarePacking.Deficiency.WallSequence
