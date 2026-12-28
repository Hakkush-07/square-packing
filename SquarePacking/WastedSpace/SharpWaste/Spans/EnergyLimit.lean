module

public import SquarePacking.WastedSpace.SharpWaste.Spans.ScaledCharges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two limits, uniform in the actual charges

The normalized peak and return can vary with every board. Compactness
of a fixed box is enough to take both limits without choosing limits
of the physical measures.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Filter Topology

def chargeBox (ε M : ℝ) :=
  Icc ε (2*M + 2*ε) ×ˢ (Icc 0 (2*M + ε) ×ˢ Icc 0 (2*M + ε))

def Within (ε M : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :=
  ∀ A ∈ Icc ε (2*M + 2*ε), ∀ P ∈ Icc 0 (2*M + ε), ∀ N ∈ Icc 0 (2*M + ε),
    f A P N < A * price A * (P + N) + t

theorem uniform_within {ε M t : ℝ} (pe : 0 < ε) {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (cont : ∀ A > 0, ∀ P N, ContinuousAt
      (fun z : ℝ × ℝ × ℝ × ℝ => F z.1 z.2.1 z.2.2.1 z.2.2.2) (0,A,P,N))
    (small : Within ε M (F 0) t) :
    ∀ᶠ y in 𝓝 (0 : ℝ), Within ε M (F y) t := by
  have hc : IsCompact (chargeBox ε M) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have all := hc.eventually_forall_of_forall_eventually (x₀ := 0)
    (P := fun y z => F y z.1 z.2.1 z.2.2 < z.1 * price z.1 * (z.2.1 + z.2.2) + t) (by
      rintro ⟨A,P,N⟩ ⟨ha,hp,hn⟩
      have h := small A ha P hp N hn
      have m : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ =>
          z.2.1 * price z.2.1 * (z.2.2.1 + z.2.2.2) + t) (0,A,P,N) := by
        unfold price distance
        fun_prop
      exact (cont A (pe.trans_le ha.1) P N).eventually_lt m h)
  filter_upwards [all] with y h
  exact fun A ha P hp N hn => h (A,P,N) ⟨ha,hp,hn⟩

theorem zero_energy {A : ℝ} (pa : 0 < A) (B M P N : ℝ) :
    limitingEnergy 0 B M A P N = A * price A * (P+N) := by
  have eq : A / distance A / 2 = price A := by
    rw [← (balance pa).1]
    ring
  unfold limitingEnergy separateLimit
  change _ = A * price A * (P+N)
  rw [show A / distance A = 2 * price A by linarith only [eq]]
  unfold price
  ring

theorem small_shift {ε M : ℝ} (pe : 0 < ε) (B : ℝ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 2 ∧ s * (2*M + 2*ε) ≤ 1 / 4 ∧
      Within ε M (limitingEnergy s B M) (tolerance ε / 4) := by
  have a : ∀ᶠ s in 𝓝 (0 : ℝ), Within ε M (limitingEnergy s B M) (tolerance ε / 4) := by
    apply uniform_within (F := fun s => limitingEnergy s B M) pe
    · intro A pa P N
      have d := (distance_pos pa).ne'
      unfold limitingEnergy separateLimit distance
      unfold distance at d
      fun_prop (disch := assumption)
    intro A ha P _ N _
    rw [zero_energy (pe.trans_le ha.1)]
    exact lt_add_of_pos_right _ (div_pos (tolerance_pos pe) (by norm_num))
  have h : ∀ᶠ s in 𝓝 (0 : ℝ), s * (2*M + 2*ε) < 1 / 4 :=
    (continuousAt_id.mul_const _).eventually (gt_mem_nhds (by simp))
  have g : ∀ᶠ s in 𝓝 (0 : ℝ), s < 1 / 2 := gt_mem_nhds (by norm_num)
  have pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s,ps,u,v,z⟩ := (pos.and ((g.and (h.and a)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨s,ps,u.le,v.le,z⟩

end SquarePacking.WastedSpace.SharpWaste.Spans
