module

public import SquarePacking.Deficiency.WallSequence.Charges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One bound for every eligible jump -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open WallPrice

namespace Price

local notation "↑ₑ" => ENNReal.ofReal

theorem extra_bound {s x F V ω : ℝ} {j pay : ℝ≥0∞} (ps : 0 < s) (px : 0 < x)
    (pf : 0 < F) (pv : 0 < V) (pw : 0 < ω) (cost : j ≤ ↑ₑ (jump s F V x ω)) :
    let u := x ^ (-1 / 6 : ℝ)
    let h := s ^ 4 / (x ^ (-1 / 3 : ℝ)) ^ 2
    pay ≤ ↑ₑ (5 * (h * x)) →
    ↑ₑ (4 * u) * (↑ₑ (1 / 4) * (2 * pay)) + j ≤ ↑ₑ (extra s F V x ω) := by
  intro u h resp
  have pr : 0 < radius x := by unfold radius; positivity
  have n1 : 0 ≤ sides s F x := by unfold sides; dsimp only; positivity
  have n2 : 0 ≤ potential x := by unfold potential depth; dsimp only; positivity
  have n3 : 0 ≤ movement s F x := by unfold movement; dsimp only; positivity
  have n4 : 0 ≤ jump s F V x ω := by unfold jump; dsimp only; positivity
  unfold extra
  dsimp only
  exact plus (by positivity) n4 (times (by positivity) le_rfl (times (by positivity)
    le_rfl (twice resp))) cost

theorem uniform {s K F V B ρ θ x ω α z : ℝ} {len high pay mass floor j joint travel ph : ℝ≥0∞}
    (ps : 0 < s) (small : s ^ 4 ≤ 1) (pk : 0 < K) (pf : 0 < F) (pv : 0 < V)
    (pb : 0 ≤ B) (pr : 0 < ρ) (pt : 0 ≤ θ) (px : 0 < x) (pw : 0 < ω) (pa : 0 < α)
    (lower : s ^ 2 ≤ z) (higher : z * s ^ 2 ≤ 1)
    (size : mass ≤ ↑ₑ (V * x)) (pairCost : joint + travel ≤ ↑ₑ (pair B x ω))
    (phaseCost : ph ≤ ↑ₑ (phase s K ρ θ x ω α)) :
    let u := x ^ (-1 / 6 : ℝ)
    let μ := x ^ (-1 / 2 : ℝ)
    let e := x ^ (-1 / 3 : ℝ)
    ↑ₑ μ * len + ↑ₑ u * (↑ₑ (1 / 2) * high) + ↑ₑ (1 + u) * floor ≤ ↑ₑ (peak B x ω) →
    ↑ₑ (4 * u) * (↑ₑ (1 / 4) * (2 * pay)) + j ≤ ↑ₑ (extra s F V x ω) →
    residual s z (Real.sqrt (8 * z)) e u μ len (↑ₑ (ω * radius x)) high pay mass
      floor j joint travel ph ≤ ↑ₑ (bound s K F V B ρ θ x ω α) := by
  intro u μ e first second
  have zl := (le_div_iff₀ (sq_pos_of_pos ps)).mpr higher
  have dl : low s ≤ Real.sqrt (8 * z) := Real.sqrt_le_sqrt (by gcongr)
  have dh : Real.sqrt (8 * z) ≤ upper s := Real.sqrt_le_sqrt (by gcongr)
  have pd : 0 < low s := by unfold low; positivity
  have pD : 0 < upper s := by unfold upper; positivity
  have pz := (sq_pos_of_pos ps).trans_le lower
  have ep : 0 < e := by unfold e; positivity
  have pn : 0 < radius x := by unfold radius; positivity
  have pm : 0 ≤ peak B x ω := by unfold peak; dsimp only; positivity
  have np : 0 ≤ pair B x ω := by unfold pair; dsimp only; positivity
  have nh : 0 ≤ phase s K ρ θ x ω α := by
    have : 0 < 2 - s ^ 4 := by linarith
    unfold phase
    dsimp only
    positivity
  have nj : 0 ≤ extra s F V x ω := by
    have n1 : 0 ≤ sides s F x := by unfold sides; dsimp only; positivity
    have n2 : 0 ≤ potential x := by unfold potential depth; dsimp only; positivity
    have n3 : 0 ≤ movement s F x := by unfold movement; dsimp only; positivity
    have n4 : 0 ≤ jump s F V x ω := by unfold jump; dsimp only; positivity
    unfold extra
    dsimp only
    positivity
  unfold WallPrice.residual bound
  dsimp only
  refine times (by positivity) (ENNReal.ofReal_le_ofReal (by gcongr)) ?_
  refine plus (by positivity) (by positivity) ?_ (times (by positivity) le_rfl phaseCost)
  refine plus (by positivity) (by positivity) ?_ (times (by positivity) le_rfl pairCost)
  refine plus (by positivity) (by positivity) ?_
    (times (by positivity) le_rfl (times (by positivity) le_rfl size))
  refine plus (by positivity) (by positivity) ?_
    (times (by positivity) (ENNReal.ofReal_le_ofReal (by gcongr)) second)
  exact plus (by positivity) (by positivity)
    (times (by positivity) (ENNReal.ofReal_le_ofReal (by gcongr)) (twice le_rfl))
    (times (by positivity) (ENNReal.ofReal_le_ofReal (by gcongr)) first)

end Price

end SquarePacking.Deficiency.WallSequence
