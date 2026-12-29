module

public import SquarePacking.Deficiency.WallSequence.Payments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Displacement and phase on one interval -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open WallPrice

namespace Price

local notation "↑ₑ" => ENNReal.ofReal

theorem jump_bound {s x F V M ω : ℝ} {mass len side pot shift : ℝ≥0∞}
    (ps : 0 < s) (px : 0 < x) (pf : 0 < F) (pv : 0 < V) (pw : 0 < ω)
    (steep : 1 / ω ≤ M) (size : mass ≤ ↑ₑ (V * x)) (length : len ≤ ↑ₑ (radius x))
    (sa : side ≤ ↑ₑ (sides s F x)) (pa : pot ≤ ↑ₑ (potential x))
    (ma : shift ≤ ↑ₑ (movement s F x)) :
    let e := x ^ (-1 / 3 : ℝ)
    let u := x ^ (-1 / 6 : ℝ)
    let h := s ^ 4 / e ^ 2
    let rate := (2 * ω + (1 / s ^ 2 + 1) / M + ω) / s ^ 2
    displacement u rate (e / s ^ 2) (↑ₑ (ω * x ^ 2)) len (↑ₑ (12 * h) * mass) side pot shift ≤
      ↑ₑ (jump s F V x ω) := by
  intro e u h rate
  have pr : 0 < radius x := by unfold radius; positivity
  have n1 : 0 ≤ sides s F x := by unfold sides; dsimp only; positivity
  have n2 : 0 ≤ potential x := by unfold potential depth; dsimp only; positivity
  have n3 : 0 ≤ movement s F x := by unfold movement; dsimp only; positivity
  have less : (1 / s ^ 2 + 1) / M ≤ (1 / s ^ 2 + 1) * ω := by
    have pm := (by positivity : 0 < 1 / ω).trans_le steep
    rw [div_le_iff₀ pm, mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (by
      rw [mul_comm]; exact (div_le_iff₀ pw).mp steep)
  unfold displacement jump
  dsimp only
  apply plus (by positivity) (by positivity)
  · exact times (by positivity) le_rfl (plus (by positivity) n3
      (plus (by positivity) n2 (times (by positivity) le_rfl sa) pa) ma)
  apply plus (by positivity) (by positivity)
  · refine times (by positivity) (ENNReal.ofReal_le_ofReal ?_)
      (times (by positivity) le_rfl size)
    unfold rate
    gcongr
  exact times (by positivity) le_rfl (plus (by positivity) (by positivity) le_rfl
    (times (by positivity) le_rfl length))

theorem phase_bound {s K x ρ θ ω α q : ℝ} {len Z T : ℝ≥0∞}
    (small : s ^ 4 ≤ 1) (pk : 0 < K) (px : 0 < x) (pr : 0 < ρ)
    (pt : 0 ≤ θ) (pw : 0 < ω) (pa : 0 < α) (hq : |q| ≤ K)
    (length : len ≤ ↑ₑ (radius x)) (short : len ≤ ↑ₑ (radius x * ρ))
    (hz : Z ≤ ↑ₑ (α * radius x)) (ht : T ≤ ↑ₑ (α * radius x)) :
    let u := x ^ (-1 / 6 : ℝ)
    let d := (x ^ (-1 / 3 : ℝ)) ^ 2
    ↑ₑ (4 * u) * len + (↑ₑ (4 / (2 - s ^ 4)) *
      (↑ₑ (WallPhase.error α θ u q) * len + 2 * (↑ₑ (ω * radius x) + Z + 3 * T)) +
        ↑ₑ (4 / d)) ≤ ↑ₑ (phase s K ρ θ x ω α) := by
  intro u d
  have pn : 0 < radius x := by unfold radius; positivity
  have pd : 0 < 2 - s ^ 4 := by linarith
  unfold phase
  dsimp only
  apply plus (by positivity) (by positivity) (times (by positivity) le_rfl length)
  apply plus (by positivity) (by positivity) _ le_rfl
  apply times (by positivity) le_rfl
  apply plus (by positivity) (by positivity)
  · apply times (by positivity) _ short
    apply ENNReal.ofReal_le_ofReal
    unfold WallPhase.error u
    gcongr
  exact twice (plus (by positivity) (by positivity)
    (plus (by positivity) (by positivity) le_rfl hz) (thrice ht))

theorem peak_bound {x ω B w : ℝ} {len high : ℝ≥0∞}
    (px : 0 < x) (pw : 0 < ω) (pb : 0 ≤ B) (waste : w ≤ x)
    (length : len ≤ ↑ₑ (radius x)) (thin : high ≤ ↑ₑ (5 * x)) :
    let u := x ^ (-1 / 6 : ℝ)
    ↑ₑ (x ^ (-1 / 2 : ℝ)) * len + ↑ₑ u * (↑ₑ (1 / 2) * high) +
      ↑ₑ (1 + u) * ↑ₑ (2 * ω * (B * w)) ≤ ↑ₑ (peak B x ω) := by
  intro u
  have pr : 0 < radius x := by unfold radius; positivity
  unfold peak
  dsimp only
  exact plus (by positivity) (by positivity)
    (plus (by positivity) (by positivity) (times (by positivity) le_rfl length)
      (times (by positivity) le_rfl (times (by positivity) le_rfl thin)))
    (times (by positivity) le_rfl (ENNReal.ofReal_le_ofReal (by gcongr)))

theorem pair_bound {x ω B w C : ℝ} (px : 0 < x) (pw : 0 < ω) (pb : 0 ≤ B)
    (nw : 0 ≤ w) (waste : w ≤ x) (hc : C ≤ x ^ (1 / 24 : ℝ)) :
    let u := x ^ (-1 / 6 : ℝ)
    let d := (x ^ (-1 / 3 : ℝ)) ^ 2
    let W := x ^ (1 / 8 : ℝ)
    ↑ₑ (ω * w / d) + ↑ₑ (1 + u) * ↑ₑ ((2 * W + 2) * C * (B * w)) ≤ ↑ₑ (pair B x ω) := by
  intro u d W
  unfold pair
  dsimp only
  exact plus (by positivity) (by positivity) (ENNReal.ofReal_le_ofReal (by gcongr))
    (times (by positivity) le_rfl (ENNReal.ofReal_le_ofReal (by gcongr)))

end Price

end SquarePacking.Deficiency.WallSequence
