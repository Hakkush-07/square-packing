module

public import SquarePacking.Deficiency.WallSequence.Models
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Shortfalls on the finite sample -/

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

namespace Stable

variable {s : Stable p i A T K t u v} {k : ℕ} {a : Fin t} {y ρ θ : ℝ} {w : Fin t × ℝ → Fin n → ℝ}

local notation "↑ₑ" => ENNReal.ofReal

/-- For a fixed strip use the least common error over all eligible
pairs. This avoids having to choose one sequence of fit tolerances
before the two limits. The empty family has error zero. -/
def shortfall (s : Stable p i A T K t u v) (d : Control p i)
    (w : Fin t × ℝ → Fin n → ℝ) (y : ℝ) (j : ℕ) (a : Fin t) (r k : ℕ) :=
  ⨆ (x : Point) (z : Point) (_ : s.node w a y k x) (_ : s.node w a y k z)
      (_ : x.1 ≤ z.1) (_ : x.2 ≠ z.2),
    ↑ₑ (4 * Real.sqrt (8 * |z.2 - x.2|)) *
      volume (interval (s.base k a) (p k).radius ((1 - step r) * step r) y) -
    ↑ₑ (p k).radius * (∫⁻ h in interval (s.base k a) (p k).radius (step r) y,
      (p k).charge i j (d.w k) x.1 z.1 h)

theorem shortfall_le (d : Control p i) (j r : ℕ) {b : ℝ≥0∞} :
    s.shortfall d w y j a r k ≤ b ↔
      ∀ x z : Point, s.node w a y k x → s.node w a y k z → x.1 ≤ z.1 → x.2 ≠ z.2 →
        ↑ₑ (4 * Real.sqrt (8 * |z.2 - x.2|)) *
          volume (interval (s.base k a) (p k).radius ((1 - step r) * step r) y) ≤
        ↑ₑ (p k).radius * (∫⁻ h in interval (s.base k a) (p k).radius (step r) y,
          (p k).charge i j (d.w k) x.1 z.1 h) + b := by
  simp only [shortfall, iSup_le_iff, tsub_le_iff_left]

theorem shortfall_bound (d : Control p i) (fit : s.Fits w) (pk : 0 < K) {j r : ℕ} {F : ℝ}
    (pf : 0 < F) (ready : (p k).Ready i j K F) (close : s.Close w k a y (step r) θ)
    (strip : interval (s.base k a) (p k).radius (step r) y ⊆ s.region k a)
    (margins : let q := p k
      q.E ^ (1 / 24 : ℝ) * q.E ≤ step r ^ 2 / 4 * q.radius ∧
      ((⌈Price.depth q.E⌉₊ : ℝ) + 1) * q.shift j ≤ step r ^ 2 / 4 * q.radius ∧
      1 + 1 / q.d ≤ step r / 2 * q.radius)
    (window : let xs := columns m (extend u) ++ columns m (extend v)
      ∀ x ∈ 0 :: xs.map (w (a, y)), ∀ z ∈ 0 :: xs.map (w (a, y)), x ≠ z →
        step j ^ 2 ≤ |z - x| ∧ |z - x| * step j ^ 2 ≤ 1) :
    s.shortfall d w y j a r k ≤ ↑ₑ (Price.bound (step j) K F d.C (diskArea 200).toReal
      (step r) θ (p k).E (step (p k).r) (s.α k)) := by
  apply (shortfall_le d j r).mpr
  intro x z hx hz le ne
  obtain ⟨size, mem⟩ := node_size fit pk hz
  obtain ⟨lower, upper⟩ := window _ (node_size fit pk hx).2 _ mem ne
  obtain ⟨entry, returns, width⟩ := margins
  have pr := step_pos r
  have room : ∀ t ∈ interval (s.base k a) (p k).radius (step r) y,
      rowSpan t (1 / (p k).d) ⊆ Icc 0 (p k).k := by
    by_cases zero : x.2 = 0
    · exact close.room pr width hz (fun h => ne (zero.trans h.symm))
    exact close.room pr width hx zero
  obtain ⟨a', b', l, r', eq, win⟩ := Board.intervals pr (by linarith [step_small r])
    (strip.trans (s.inside k a)) room entry returns
  rw [eq]
  exact ready.compare pk pf pr (s.positive k) close.pos.le d.positive (d.meas k) (d.along k)
    (d.lines k) (d.bound k) win (close.model fit strip room win.inside hx)
    (close.model fit strip room win.inside hz) le size lower upper

end Stable

end SquarePacking.Deficiency.WallSequence
