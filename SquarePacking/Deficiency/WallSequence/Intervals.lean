module

public import SquarePacking.Deficiency.WallSequence.Readiness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Room for the entry span and all the return heights -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open WastedSpace.SharpWaste
open Filter Spans WallAllocation LocalEstimates Sampling WallPrice
open WallEndpoints (left right)

variable {c A T K : ℝ} {p : ℕ → Board c} {i : Fin 4} {l b : ℝ≥0∞} {h : ℕ → ℝ≥0∞}
    {m n t : ℕ} {u v : Fin m → Option (Fin n)}

theorem Board.intervals {q : Board c} {j : ℕ} {ρ A y : ℝ} (pr : 0 < ρ) (sr : ρ ≤ 1)
    (halfway : interval A q.radius ρ y ⊆ half q.height (far i))
    (room : ∀ z ∈ interval A q.radius ρ y, rowSpan z (1 / q.d) ⊆ Icc 0 q.k)
    (entry : q.E ^ (1 / 24 : ℝ) * q.E ≤ ρ ^ 2 / 4 * q.radius)
    (returns : ((⌈Price.depth q.E⌉₊ : ℝ) + 1) * q.shift j ≤ ρ ^ 2 / 4 * q.radius) :
    ∃ a b l r : ℝ, interval A q.radius ((1 - ρ) * ρ) y = Icc a b ∧
      q.Interior i j ρ a b l r (interval A q.radius ρ y) := by
  let R := q.radius
  let u := (1 - ρ) * ρ
  let g := (1 - ρ / 2) * ρ
  have pR : 0 < R := q.radius_pos
  have le : u ≤ ρ := by unfold u; nlinarith
  have short : volume (interval A R u y) ≤ ENNReal.ofReal (R * ρ) := by
    rw [interval_length pR, ← ENNReal.ofReal_mul pR.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left le pR.le)
  have long := ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right pR.le sr)
  have gap : 0 ≤ ρ ^ 2 / 4 * R := by positivity
  refine ⟨A + R * (y - u / 2), A + R * (y + u / 2), A + R * (y - g / 2),
    A + R * (y + g / 2), rfl, halfway, room, ?_, short, short.trans long, ?_, ?_, ?_⟩
  · rw [interval_length pR, ← ENNReal.ofReal_mul pR.le]
    exact long
  · intro z hz
    change A + R * (y - u / 2) ≤ z ∧ z ≤ A + R * (y + u / 2) at hz
    change _ ≤ _ * R at entry
    unfold u at hz
    unfold g
    exact Icc_subset_Icc (by linarith only [hz.1, entry]) (by linarith only [hz.2, entry])
  · change Icc _ _ ⊆ Icc (A + R * (y - ρ / 2)) (A + R * (y + ρ / 2))
    unfold g
    exact Icc_subset_Icc (by linarith only [gap]) (by linarith only [gap])
  · change _ ≤ _ * R at returns
    change Icc _ _ ⊆ Icc (A + R * (y - ρ / 2)) (A + R * (y + ρ / 2))
    unfold g
    exact Icc_subset_Icc (by linarith only [returns]) (by linarith only [returns])

namespace Stable

variable (s : Stable p i A T K t u v) {k : ℕ} {a : Fin t} {y ρ θ : ℝ} {w : Fin t × ℝ → Fin n → ℝ}

/-- Estimates at a continuity height on the given reference band. -/
structure Close (w : Fin t × ℝ → Fin n → ℝ) (k : ℕ) (a : Fin t) (y ρ θ : ℝ) : Prop where
  pos : 0 < θ
  small : θ ≤ 1
  sep : ∀ x, w (a, y) x ≠ 0 → 3 * s.α k + θ ≤ |w (a, y) x|
  near : ∀ x z, |z - y| ≤ ρ → |s.slope k a x z - w (a, y) x| ≤ θ

variable {s}

theorem Close.room (ok : s.Close w k a y ρ θ) (pr : 0 < ρ)
    (space : 1 + 1 / (p k).d ≤ ρ / 2 * (p k).radius)
    {z : Point} (hz : s.node w a y k z) (nz : z.2 ≠ 0) :
    ∀ t ∈ interval (s.base k a) (p k).radius ρ y, rowSpan t (1 / (p k).d) ⊆ Icc 0 (p k).k := by
  rcases hz with ⟨_, zero⟩ | ⟨x, _, ne, rfl⟩
  · exact (nz zero).elim
  have live (r : ℝ) (hr : |r - y| ≤ ρ) :
      -1 < s.base k a + (p k).radius * r ∧
        s.base k a + (p k).radius * r < (p k).k + 1 := by
    obtain ⟨_, reg⟩ := s.regular k x
    by_contra bad
    have off := reg.outside (s.base k a + (p k).radius * r)
      (not_and_or.mp bad |>.imp le_of_not_gt le_of_not_gt)
    have close := ok.near x r hr
    rw [slope, off, zero_div, zero_sub, abs_neg] at close
    linarith [ok.sep x ne, s.positive k]
  have first := (live (y - ρ) (by rw [sub_right_comm, sub_self, zero_sub, abs_neg,
    abs_of_pos pr])).1
  have last := (live (y + ρ) (by rw [add_sub_cancel_left, abs_of_pos pr])).2
  intro t ht
  exact Icc_subset_Icc (by linarith only [first, ht.1, space])
    (by linarith only [last, ht.2, space])

end Stable

end SquarePacking.Deficiency.WallSequence
