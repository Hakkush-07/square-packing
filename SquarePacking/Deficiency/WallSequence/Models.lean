module

public import SquarePacking.Deficiency.WallSequence.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Endpoint models at almost every reference height -/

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

theorem node_size (fit : s.Fits w) (pk : 0 < K) {z : Point} (hz : s.node w a y k z) :
    |z.2| ≤ K ∧ z.2 ∈ 0 :: (columns m (extend u) ++ columns m (extend v)).map (w (a, y)) := by
  rcases hz with ⟨_, zero⟩ | ⟨x, hx, _, rfl⟩
  · rw [zero, abs_zero]
    exact ⟨pk.le, List.mem_cons_self⟩
  exact ⟨fit.size _ _, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, hx, rfl⟩)⟩

theorem Close.model (ok : s.Close w k a y ρ θ) (fit : s.Fits w)
    (strip : interval (s.base k a) (p k).radius ρ y ⊆ s.region k a)
    (room : ∀ r ∈ interval (s.base k a) (p k).radius ρ y,
      rowSpan r (1 / (p k).d) ⊆ Icc 0 (p k).k)
    {G : Set ℝ} (inside : G ⊆ interval (s.base k a) (p k).radius ρ y)
    {z : Point} (hz : s.node w a y k z) : (p k).Model i K (s.α k) θ G z := by
  rcases hz with ext | ⟨x, _, ne, rfl⟩
  · exact ⟨∅, MeasurableSet.empty, by simp, Or.inl ext⟩
  obtain ⟨Z, mz, size, line⟩ := (s.tested k x).1
  have narrow : G ⊆ (p k).zone (p k).radius (s.sample k).G := by
    intro r hr
    have span := room r (inside hr)
    have pd := (p k).d_pos
    have nn : 0 ≤ 1 / (p k).d := by positivity
    exact ⟨mem_iUnion₂.mpr ⟨((s.labels k).cells a).val, ((s.labels k).cells a).property,
      strip (inside hr)⟩, span ⟨sub_le_self _ nn, le_add_of_nonneg_right nn⟩⟩
  have pp := (p k).radius_pos
  refine ⟨Z, mz, size, Or.inr ⟨⟨line.board, line.regular, line.bound, line.margin,
    fun r hr => line.model r (narrow hr)⟩, ok.sep x ne, add_le_add (fit.size _ _) ok.small, ?_⟩⟩
  intro r hr
  let t := (r - s.base k a) / (p k).radius
  have h := inside hr
  have close : |t - y| ≤ ρ := by
    unfold t
    rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ pp, div_le_iff₀ pp]
    constructor <;> linarith only [h.1, h.2]
  have near := ok.near x t close
  have eq : s.base k a + (p k).radius * t = r := by
    unfold t
    rw [mul_div_cancel₀ _ pp.ne']
    ring
  rw [slope, eq] at near
  exact near

/-- First shrink the fit tolerance for the finite list, then the
interval, and only then take sufficiently late packings. -/
theorem close_at {ε : ℝ} (pe : 0 < ε) (a : Fin t) (j : ℕ)
    (approx : ∀ (x : Fin n), ∀ η > (0 : ℝ), ∃ r > (0 : ℝ), ∀ᶠ k in atTop,
      ∀ z, |z - y| ≤ r → |s.slope k a x z - w (a, y) x| ≤ η) :
    ∃ θ > (0 : ℝ), Price.factor (step j) * θ < ε ∧
      ∀ᶠ r in atTop, ∀ᶠ k in atTop, s.Close w k a y (step r) θ := by
  have separate : ∀ᶠ i in atTop, ∀ x, w (a, y) x ≠ 0 → 4 * step i ≤ |w (a, y) x| := by
    refine eventually_all.mpr fun x => ?_
    by_cases nz : w (a, y) x = 0
    · exact Eventually.of_forall fun _ hx => (hx nz).elim
    have small := step_limit.const_mul 4
    rw [mul_zero] at small
    exact (small.eventually (ge_mem_nhds (abs_pos.mpr nz))).mono fun _ b _ => b
  have err := step_limit.const_mul (Price.factor (step j))
  rw [mul_zero] at err
  obtain ⟨d, sep, tiny⟩ := (separate.and (err.eventually (gt_mem_nhds pe))).exists
  refine ⟨step d, step_pos d, tiny, ?_⟩
  have near : ∀ᶠ r in atTop, ∀ x : Fin n, ∀ᶠ k in atTop,
      ∀ z, |z - y| ≤ step r → |s.slope k a x z - w (a, y) x| ≤ step d := by
    refine eventually_all.mpr fun x => ?_
    obtain ⟨r, pr, ok⟩ := approx x (step d) (step_pos d)
    filter_upwards [step_limit.eventually (ge_mem_nhds pr)] with i hi
    exact ok.mono fun _ good z hz => good z (hz.trans hi)
  filter_upwards [near] with r ready
  filter_upwards [eventually_all.mpr ready, s.shrink.eventually (ge_mem_nhds (step_pos d))]
    with k line small
  refine ⟨step_pos d, by linarith [step_small d], ?_, line⟩
  intro x hx
  linarith [sep x hx]

end Stable

end SquarePacking.Deficiency.WallSequence
