module

public import SquarePacking.Deficiency.WallSequence.Width
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common height with the limiting low price -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open WastedSpace.SharpWaste
open Filter Spans Charging PhysicalWindows WallAllocation
open WallEndpoints (left right)

open Sampling

variable {c : ℝ} {p : ℕ → Board c} {i : Fin 4} {l b : ℝ≥0∞} {h : ℕ → ℝ≥0∞}

theorem Limits.small (f : Limits p i l b h) {θ : ℝ} (pt : 0 < θ) :
    ∀ᶠ n in atTop, step (p n).r ≤ θ :=
  (step_limit.comp f.grows).eventually (ge_mem_nhds pt)

theorem Limits.angle (f : Limits p i l b h) (pc : 0 < c) :
    ∀ᶠ n in atTop, (p n).E ^ (-1 / 12 : ℝ) ≤ Real.pi / 8 := by
  filter_upwards [(f.scale_limit pc).eventually (WallEndpoints.label_scales zero_lt_one 1 1)]
    with n sz
  have cut := sz.2.2.1
  unfold slopeCutoffAngle at cut
  linarith [Real.pi_pos]

theorem limit_upper {a : ℕ → ℝ≥0∞} {x : ℝ≥0∞} {t : ℝ}
    (lim : Tendsto a atTop (𝓝 x)) (fin : x ≠ ∞) (lt : x.toReal < t) :
    ∀ᶠ n in atTop, a n ≤ ENNReal.ofReal t :=
  lim.eventually (ge_mem_nhds ((ENNReal.lt_ofReal_iff_toReal_lt fin).mpr lt))

/-- Price the two halves with the same peak. L is any fixed strict upper
bound on the limiting low cost, so no division by that cost is needed. -/
theorem Limits.height (f : Limits p i l b h) (pc : 0 < c)
    (tests : HasPassages p (direction i)) {ε L : ℝ} (pe : 0 < ε) (hl : l.toReal < L) :
    ∀ᶠ n in atTop,
      let q := p n
      let μ := volume.restrict (Ioc (0 : ℝ) q.k)
      let price := q.E / q.height * L
      ∃ z ∈ band q.height q.E (far i), ∃ j ≤ q.k,
        Coverage (μ.restrict (Iic (j : ℝ))) (phase q.P (direction i) z)
          ε (ε + step q.r) price ∧
        Coverage (μ.restrict (Iic (j : ℝ))ᶜ) (phase q.P (direction i) z)
          ε (ε + step q.r) price := by
  obtain ⟨θ, pt, st, test⟩ := slack hl
  have lowBound := limit_upper f.low f.finiteLow (lt_add_of_pos_right l.toReal pt)
  have nl : 0 < L := ENNReal.toReal_nonneg.trans_lt hl
  filter_upwards [f.board_limit.eventually (room pc (1 / θ)), f.angle pc, f.small pt,
    lowBound, tests pt pe 1 (2 / ε)] with n size angle small bound pass
  intro q μ price
  let d := direction i
  have pos := q.positive
  have pk := q.height_pos
  have sq : q.E ^ 2 ≤ θ * q.height := by
    rw [q.scale, mul_comm θ, ← div_le_iff₀ pt]
    simpa only [div_mul_eq_mul_div, one_mul] using size
  have ps := step_pos q.r
  obtain ⟨X, mx, loss, keep⟩ := (q.cut d).heights
  obtain ⟨mb, sub, board⟩ := band_part pos (far i)
  let G := band q.height q.E (far i) \ X
  have width := available (far i) pk pt st sq small mx loss
  rw [Board.low_eq] at bound
  have charge := enough pk pos ENNReal.toReal_nonneg nl pt st ps.le small
    (q.P.waste_nonneg q.side_pos.le q.side_pos.le) q.waste test bound width
  obtain ⟨z, hz, j, hj, leftTest, rightTest⟩ := common_height (P := q.P) pos angle
    (by positivity) q.weight.narrow ps.le (by positivity : 0 ≤ q.E / q.height * L)
    ps.le (ε := ε) pass (q.grid d) (q.span d) (G := G) (mb.diff mx)
    (sdiff_subset.trans sub) (sdiff_subset.trans board)
    (fun z hz => keep z ⟨(board hz.1).1, (board hz.1).2.trans (Nat.cast_le.mpr q.fits)⟩ hz.2) charge
  exact ⟨z, hz.1, j, hj, leftTest, rightTest⟩

end SquarePacking.Deficiency.WallSequence
