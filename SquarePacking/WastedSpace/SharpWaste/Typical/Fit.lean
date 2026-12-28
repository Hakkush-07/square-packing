module

public import SquarePacking.WastedSpace.SharpWaste.Typical.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Principal intervals for the actual and smoothed inclinations
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Typical

open Spans Charging Filter

/-- Energy, squared distance to the block, and energy away from its
height. Here x is the thirtieth root of the side of the board. -/
def Fits (g : ℝ → ℝ) (x a Q ε l s : ℝ) :=
  ENNReal.ofReal (Q - ε) ≤ traceEnergy g ∧ traceEnergy g ≤ ENNReal.ofReal (Q + ε) ∧
    (∫⁻ t, ENNReal.ofReal ((g t - block (Icc l s) (a / x ^ 12) t) ^ 2)) ≤ ENNReal.ofReal ε ∧
    ∀ ρ > (0 : ℝ), (∫⁻ t in {t | ρ ≤ |g t * x ^ 12 - a|}, ENNReal.ofReal (g t ^ 2)) ≤
      ENNReal.ofReal ((1 + a / ρ) * ε)

/-- The actual and smoothed fields share the same interval on the board. -/
def Matches (α g : ℝ → ℝ) (x a Q ε : ℝ) :=
  ∃ l s, 0 ≤ l ∧ l < s ∧ s ≤ x ^ 30 ∧ |(s - l) / x ^ 24 - Q / a ^ 2| ≤ ε ∧
    Fits α x a Q ε l s ∧ Fits g x a Q ε l s

variable {g α f e : ℝ → ℝ} {Q x a ε l s v u T η τ r c : ℝ}

theorem fits_of_error (mg : Measurable g) (ng : ∀ t, 0 ≤ g t) (px : 0 < x) (pa : 0 < a)
    (low : ENNReal.ofReal (Q - ε) ≤ traceEnergy g)
    (up : traceEnergy g ≤ ENNReal.ofReal (Q + ε))
    (cost : (∫⁻ t, ENNReal.ofReal (e t)) ≤ ENNReal.ofReal ε)
    (cmp : ∀ t, |g t ^ 2 - block (Icc l s) (a / x ^ 12) t ^ 2| ≤ e t) :
    Fits g x a Q ε l s := by
  refine ⟨low,up,le_trans ?_ cost,fun _ pr => tail_energy px pa pr mg ng cost cmp⟩
  apply lintegral_mono
  intro t
  exact ENNReal.ofReal_le_ofReal ((squared_distance (ng t)
    (indicator_nonneg (fun _ _ => by positivity) t)).trans (cmp t))

theorem Section.matches (h : Section f g α x a u T η τ v)
    (pa : 0 < a) (pt : 0 < T) (pu : 0 < u) (pv : 0 < v) (ph : 0 < η)
    (pτ : 0 < τ) (hr : 0 < r) (hu : r < 1) (hx : 1 ≤ x)
    (tiny : 36 * u ≤ a) (room : 36 * u * (T + a) ≤ v * a ^ 2)
    (fee : (2 * penalty a T u + T + 1) * τ ≤ v)
    (small : 6 * v < 2 * (1 - r)) (fine : 6 * v ≤ ε) (len : 6 * v ≤ ε * a ^ 2)
    (main : Principal f g x c a r u v τ) :
    Matches α g x a (2 * (1 - r)) ε := by
  obtain ⟨l,s,diff⟩ := h.total_error pa pt pu pv ph pτ hu hx tiny room fee main
  have eq : Icc l s ∩ Icc 0 (x ^ 30) = Icc (max l 0) (min s (x ^ 30)) := by
    ext t
    simp only [mem_inter_iff,mem_Icc,max_le_iff,le_min_iff]
    tauto
  dsimp only at diff
  rw [eq] at diff
  let b := block (Icc (max l 0) (min s (x ^ 30))) (a / x ^ 12)
  let e := fun t => deviation (g t) (α t) (b t)
  let Q := 2 * (1 - r)
  have pq : 0 < Q := by unfold Q; linarith
  have px := zero_lt_one.trans_le hx
  have cost : (∫⁻ t, ENNReal.ofReal (e t)) ≤ ENNReal.ofReal (5 * v) :=
    diff.trans (ENNReal.ofReal_le_ofReal (by nlinarith only [small,hr,pv]))
  have err := cost.trans (ENNReal.ofReal_le_ofReal (show 5 * v ≤ ε by linarith))
  have low := main.1
  have high := main.2.1
  rw [h.energy] at low high
  have mb : Measurable b := measurable_const.indicator measurableSet_Icc
  have range := fun {z : ℝ → ℝ} (mz : Measurable z)
      (bound : ∀ t, |g t ^ 2 - z t ^ 2| ≤ e t) =>
    energy_range h.mg mz pv.le pq.le (by positivity) low high cost bound
  have step (t) : |g t ^ 2 - b t ^ 2| ≤ e t := le_add_of_nonneg_right (abs_nonneg _)
  have raw (t) : |g t ^ 2 - α t ^ 2| ≤ e t := le_add_of_nonneg_left (abs_nonneg _)
  obtain ⟨lo,hi⟩ := range mb step
  obtain ⟨strict,length⟩ := block_length px pa (by unfold Q; linarith)
    lo hi (by positivity)
  have agree : |(min s (x ^ 30) - max l 0) / x ^ 24 - Q / a ^ 2| ≤ ε :=
    length.trans ((div_le_iff₀ (by positivity)).mpr (by linarith only [len]))
  have a0 (t) := (h.angles t).1
  have g0 (t) : 0 ≤ g t := (abs_nonneg _).trans_eq (h.signed t).symm
  refine ⟨_,_,le_max_right ..,strict,min_le_right ..,agree,?_,?_⟩
  · obtain ⟨lα,hα⟩ := range h.ma raw
    apply fits_of_error h.ma a0 px pa _ _ err
    · intro t
      exact (abs_sub_le (α t ^ 2) (g t ^ 2) (b t ^ 2)).trans_eq
        (by rw [abs_sub_comm (α t ^ 2),add_comm]; rfl)
    · exact (ENNReal.ofReal_le_ofReal (by unfold Q; linarith only [fine])).trans lα
    exact hα.trans (ENNReal.ofReal_le_ofReal (by unfold Q; linarith only [fine]))
  exact fits_of_error h.mg g0 px pa
    ((ENNReal.ofReal_le_ofReal (by linarith only [fine,pv])).trans low)
    (high.trans (ENNReal.ofReal_le_ofReal (by linarith only [fine,pv]))) err step

end SquarePacking.WastedSpace.SharpWaste.Typical
