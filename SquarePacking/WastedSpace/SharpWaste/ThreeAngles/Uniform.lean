module

public import SquarePacking.WastedSpace.SharpWaste.ThreeAngles.PathTests
public import SquarePacking.WastedSpace.SharpWaste.Spans.ScaleLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniformity for a variable large inclination

The same shift and board threshold work on a compact interval of
positive scaled inclinations, simultaneously for the two tests.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.ThreeAngles

open Spans Filter Topology

def leading (first : Bool) (d A P N : ℝ) :=
  if first then A * (A / d) * (P / 2) else A * d * N / 4

def Fits (l h ε M : ℝ) (F : Bool → ℝ → ℝ → ℝ → ℝ → ℝ) :=
  ∀ first d, d ∈ Icc l h → ∀ A ∈ Icc ε (2 * M + 2 * ε),
    ∀ P ∈ Icc 0 (2 * M + ε), ∀ N ∈ Icc 0 (2 * M + ε),
      F first d A P N < leading first d A P N + tolerance ε / 4

def limitCost (B M s : ℝ) (first : Bool) (d A P N : ℝ) :=
  separateLimit d (jumpRate first d) s B M A (keep first P) N

def finiteCost (s B T η size Z k C U V M y : ℝ) (first : Bool) (d A P N : ℝ) :=
  separateEnergy d (jumpRate first d) y s B size V M A (keep first P)
    (scaledJump y s B T η size Z k C U M N)

variable {l h ε M : ℝ}

private theorem uniform_fits (pl : 0 < l)
    {F : ℝ → Bool → ℝ → ℝ → ℝ → ℝ → ℝ}
    (cont : ∀ first d, 0 < d → ∀ A P N, ContinuousAt
      (fun z : ℝ × ℝ × ℝ × ℝ × ℝ =>
        F z.1 first z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) (0,d,A,P,N))
    (zero : Fits l h ε M (F 0)) :
    ∀ᶠ y in 𝓝 (0 : ℝ), Fits l h ε M (F y) := by
  have hc : IsCompact (Icc l h ×ˢ chargeBox ε M) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  unfold Fits
  apply eventually_all.mpr
  intro first
  have all := hc.eventually_forall_of_forall_eventually (x₀ := 0)
    (P := fun y z => F y first z.1 z.2.1 z.2.2.1 z.2.2.2 <
      leading first z.1 z.2.1 z.2.2.1 z.2.2.2 + tolerance ε / 4) (by
      rintro ⟨d,A,P,N⟩ ⟨hd,ha,hp,hn⟩
      have pd : 0 < d := pl.trans_le hd.1
      have m : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ × ℝ =>
          leading first z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 + tolerance ε / 4)
          (0,d,A,P,N) := by
        cases first <;> simp only [leading, Bool.false_eq_true, ↓reduceIte] <;>
          fun_prop (disch := positivity)
      exact (cont first d pd A P N).eventually_lt m (zero first d hd A ha P hp N hn))
  filter_upwards [all] with y test
  exact fun d hd A ha P hp N hn => test (d,A,P,N) ⟨hd,ha,hp,hn⟩

theorem choose_shift (pl : 0 < l) (pe : 0 < ε) (B : ℝ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ l ∧ s ≤ 1 / 2 ∧ s * (2*M + 2*ε) ≤ 1 / 4 ∧
      Fits l h ε M (limitCost B M s) := by
  have a : ∀ᶠ s in 𝓝 (0 : ℝ), Fits l h ε M (limitCost B M s) := by
    apply uniform_fits pl
    · intro first d pd A P N
      cases first <;> simp only [limitCost, separateLimit, keep, jumpRate,
        Bool.false_eq_true, ↓reduceIte] <;> fun_prop (disch := positivity)
    intro first d _ A _ P _ N _
    have z : limitCost B M 0 first d A P N = leading first d A P N := by
      cases first <;> simp [leading,limitCost,separateLimit,jumpRate,keep] <;> ring
    rw [z]
    exact lt_add_of_pos_right _ (div_pos (tolerance_pos pe) (by norm_num))
  have b : ∀ᶠ s in 𝓝 (0 : ℝ), s * (2*M + 2*ε) < 1 / 4 :=
    (continuousAt_id.mul_const _).eventually (gt_mem_nhds (by simp))
  have g : ∀ᶠ s in 𝓝 (0 : ℝ), s < 1 / 2 := gt_mem_nhds (by norm_num)
  have low : ∀ᶠ s in 𝓝 (0 : ℝ), s < l := gt_mem_nhds pl
  have pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s,ps,w,u,v,z⟩ :=
    (pos.and ((low.and (g.and (b.and a))).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨s,ps,w.le,u.le,v.le,z⟩

theorem choose_scale {s B η : ℝ} (pl : 0 < l) (ps : 0 < s)
    (small : Fits l h ε M (limitCost B M s)) (T size Z k C U V : ℝ) :
    ∀ᶠ x : ℝ in atTop, Fits l h ε M (finiteCost s B T η size Z k C U V M (1 / x)) := by
  have lim : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
  suffices v : ∀ᶠ y in 𝓝 (0 : ℝ),
      Fits l h ε M (finiteCost s B T η size Z k C U V M y) from lim.eventually v
  apply uniform_fits (F := finiteCost s B T η size Z k C U V M) pl
  · intro first d pd A P N
    cases first <;> simp only [finiteCost, separateEnergy, profilePrice, keep, jumpRate,
      Bool.false_eq_true, ↓reduceIte, scaledJump, scaledEndpoint, scaledArea, scaledRate] <;>
      fun_prop (disch := positivity)
  intro first d hd A ha P hp N hn
  have z : finiteCost s B T η size Z k C U V M 0 first d A P N =
      limitCost B M s first d A P N := by
    simp [finiteCost,limitCost,separateEnergy,separateLimit,profilePrice,
      scaledJump,scaledEndpoint,scaledArea,scaledRate]
  rw [z]
  exact small first d hd A ha P hp N hn

end SquarePacking.WastedSpace.SharpWaste.ThreeAngles
