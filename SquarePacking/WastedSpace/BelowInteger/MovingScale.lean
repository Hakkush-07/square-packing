module

public import SquarePacking.WastedSpace.BelowInteger.SlopeLimits
public import SquarePacking.WastedSpace.FourAngles.Upper
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing the stack slope as the distance to the integer varies

For L = k + r let Δ = 1 − r. The stack slope is t⁴. The hypothesis
Δ L^(3/7) → ∞ is exactly what is needed here to obtain t³/Δ → 0.
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace SquarePacking.WastedSpace.BelowInteger

open Block

variable {ι : Type*} {l : Filter ι} {S t p g : ι → ℝ}

open FourAngles

def parameter (L Δ : ℝ) := (scaleFactor Δ / L) ^ (1 / 10 : ℝ)

structure Optimal (l : Filter ι) (L Δ t : ι → ℝ) : Prop where
  small : Tendsto t l (𝓝 0)
  gap : Tendsto (fun i => t i ^ 3 / Δ i) l (𝓝 0)
  sizes : ∀ᶠ i in l, 0 < L i ∧ 0 < Δ i ∧ Δ i ≤ 1 ∧ 0 < t i ∧
    L i = 12 * Real.sqrt 2 * Δ i / t i ^ 10

variable {L Δ : ι → ℝ}

theorem root_limit {n : ℕ} (hn : n ≠ 0) {x : ι → ℝ}
    (pos : ∀ᶠ i in l, 0 ≤ x i) (lim : Tendsto (fun i => x i ^ n) l (𝓝 0)) :
    Tendsto x l (𝓝 0) := by
  have hp : 0 < (n : ℝ)⁻¹ := by positivity
  have u := lim.rpow_const (Or.inr hp.le)
  rw [Real.zero_rpow hp.ne'] at u
  apply u.congr'
  filter_upwards [pos] with i hi
  exact Real.pow_rpow_inv_natCast hi hn

theorem optimal (grow : Tendsto L l atTop)
    (pos : ∀ᶠ i in l, 0 < Δ i ∧ Δ i ≤ 1)
    (apart : Tendsto (fun i => Δ i * L i ^ (3 / 7 : ℝ)) l atTop) :
    Optimal l L Δ (fun i => parameter (L i) (Δ i)) := by
  let t := fun i => parameter (L i) (Δ i)
  have eq : ∀ᶠ i in l, 0 < L i ∧ 0 < Δ i ∧ Δ i ≤ 1 ∧ 0 < t i ∧
      t i ^ 10 = 12 * Real.sqrt 2 * Δ i / L i := by
    filter_upwards [grow.eventually (eventually_gt_atTop 0),pos] with i hl hd
    have := hd.1
    refine ⟨hl,hd.1,hd.2,by unfold t parameter scaleFactor; positivity,?_⟩
    unfold t parameter scaleFactor
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have pt := eq.mono fun _ e => e.2.2.2.1.le
  refine ⟨root_limit (n := 10) (by decide) pt ?_,root_limit (n := 10) (by decide) ?_ ?_,?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (grow.const_div_atTop (12 * Real.sqrt 2))
    · exact pt.mono fun _ e => pow_nonneg e _
    filter_upwards [eq] with i hi
    obtain ⟨hl,_,hd,_,e⟩ := hi
    rw [e]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hd) hl.le
  · filter_upwards [eq] with i hi
    exact div_nonneg (pow_nonneg hi.2.2.2.1.le _) hi.2.1.le
  · have u := ((tendsto_pow_atTop (by decide : (7 : ℕ) ≠ 0)).comp apart).const_div_atTop
      ((12 * Real.sqrt 2) ^ 3)
    apply u.congr'
    filter_upwards [eq] with i hi
    obtain ⟨hl,hd,_,ht,e⟩ := hi
    change (12 * Real.sqrt 2) ^ 3 / (Δ i * L i ^ (3 / 7 : ℝ)) ^ 7 = (t i ^ 3 / Δ i) ^ 10
    rw [mul_pow (Δ i),← Real.rpow_mul_natCast hl.le,show (3 / 7 : ℝ) * ↑(7 : ℕ) = ↑(3 : ℕ)
      by norm_num,Real.rpow_natCast,div_pow,← pow_mul,mul_comm (3 : ℕ),pow_mul,e]
    field_simp
  filter_upwards [eq] with i hi
  obtain ⟨hl,hd,du,ht,e⟩ := hi
  exact ⟨hl,hd,du,ht,(eq_div_iff (by positivity)).mpr
    (by rw [mul_comm]; exact (eq_div_iff hl.ne').mp e)⟩

theorem normalize {L Δ : ℝ} (hl : 0 < L) (hd : 0 < Δ) :
    L * parameter L Δ ^ 4 = scaleFactor Δ ^ (2 / 5 : ℝ) * L ^ (3 / 5 : ℝ) := by
  have hp := factor_pos hd
  unfold parameter
  rw [← Real.rpow_mul_natCast (by positivity),show (1 / 10 : ℝ) * ↑(4 : ℕ) = 2 / 5 by norm_num,
    Real.div_rpow hp.le hl.le,← mul_div_assoc,div_eq_iff (by positivity),mul_assoc,
    ← Real.rpow_add hl,show (3 / 5 : ℝ) + 2 / 5 = 1 by norm_num,Real.rpow_one,mul_comm]

end SquarePacking.WastedSpace.BelowInteger
