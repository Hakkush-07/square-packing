module

public import SquarePacking.Deficiency.WallSequence.Portions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A uniform comparison on an interior strip -/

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

open PhysicalWindows Charging WallPhase
local notation "↑ₑ" => ENNReal.ofReal

namespace Board

variable {q : Board c} {F ρ θ α : ℝ} {j : ℕ}

structure Ready (q : Board c) (i : Fin 4) (j : ℕ) (K F : ℝ) : Prop where
  tested : j ≤ q.r
  cheap : q.highCost j i ≤ 5
  energy : let δ := q.E ^ (-1 / 12 : ℝ)
           let v := q.E ^ (-1 / 8 : ℝ)
           (∫⁻ z, ↑ₑ (min ‖capField q.P.pinwheelCompletion δ z‖ (v ^ 2) ^ 2)) ≤
             ↑ₑ (q.E ^ (1 / 24 : ℝ) * q.E ^ 2 * v)
  flux : WallReturn.flux q.F (across (direction i)) (q.shift j) ≤ ↑ₑ (q.shift j * (F * q.E))
  small : let e := q.E ^ (-1 / 3 : ℝ)
          let H := e / step j ^ 2
          let v := q.E ^ (-1 / 8 : ℝ)
          K * q.d ≤ q.E ^ (-1 / 12 : ℝ) ∧ 3 * (K * q.d) ≤ q.E ^ (-1 / 2 : ℝ) ∧
            K * q.d ≤ H / 2 ∧ H ≤ 1 / 2 ∧
            2 * (1 / step j ^ 2) * e + step q.r * e ≤ v ^ 2

structure Interior (q : Board c) (i : Fin 4) (j : ℕ) (ρ a b l r : ℝ) (O : Set ℝ) : Prop where
  half_plane : O ⊆ half q.height (far i)
  board : ∀ z ∈ O, rowSpan z (1 / q.d) ⊆ Icc 0 q.k
  volume_outer : volume O ≤ ↑ₑ q.radius
  short : volume (Icc a b) ≤ ↑ₑ (q.radius * ρ)
  length : volume (Icc a b) ≤ ↑ₑ q.radius
  entry : ∀ z ∈ Icc a b, rowSpan z (q.E ^ (1 / 24 : ℝ) * q.E) ⊆ Icc l r
  inside : Icc l r ⊆ O
  returns : WallReturn.heights l r (q.shift j) ⌈Price.depth q.E⌉₊ ⊆ O

def Model (q : Board c) (i : Fin 4) (K α θ : ℝ) (G : Set ℝ) (x : Point) :=
  ∃ Z : Set ℝ, MeasurableSet Z ∧ volume Z ≤ ↑ₑ (α * q.radius) ∧
    Endpoint q.P.pinwheelCompletion (direction i) (q.E ^ (-1 / 12 : ℝ))
      q.d q.k K α θ x.1 x.2 G Z

theorem Ready.compare (rq : q.Ready i j K F) (pk : 0 < K) (pf : 0 < F) (pr : 0 < ρ)
    (pa : 0 < α) (pt : 0 ≤ θ) {V a b l r : ℝ} {O : Set ℝ} (pv : 0 < V)
    {f : Point → ℝ≥0∞} (meas : Measurable f) (along : WallVariation.Along (q.field i) f)
    (lines : Controlled (q.field i ∘ Prod.swap) (f ∘ Prod.swap))
    (total : (∫⁻ z, f z) ≤ ↑ₑ (V * q.E)) (win : q.Interior i j ρ a b l r O)
    {x z : Point} (mx : q.Model i K α θ (Icc l r) x) (mz : q.Model i K α θ (Icc l r) z)
    (order : x.1 ≤ z.1) (size : |z.2| ≤ K) (lo : step j ^ 2 ≤ |z.2 - x.2|)
    (hi : |z.2 - x.2| * step j ^ 2 ≤ 1) :
    ↑ₑ (4 * Real.sqrt (8 * |z.2 - x.2|)) * volume (Icc a b) ≤
      ↑ₑ q.radius * (∫⁻ y in O, q.charge i j f x.1 z.1 y) +
        ↑ₑ (Price.bound (step j) K F V (diskArea 200).toReal ρ θ q.E (step q.r) α) := by
  obtain ⟨Z, ma, va, leftEnd⟩ := mx
  obtain ⟨T, mb, vb, rightEnd⟩ := mz
  have ps := step_pos j
  have pe := q.positive
  have pw := step_pos q.r
  have pl : 0 ≤ (q.k : ℝ) := Nat.cast_nonneg _
  have nw := q.P.waste_nonneg pl pl
  have ep : 0 < q.E ^ (-1 / 3 : ℝ) := Real.rpow_pos_of_pos pe _
  have small := pow_le_one₀ ps.le (by linarith [step_small j] : step j ≤ 1) (n := 4)
  have pm := (by positivity : 0 < 1 / step q.r).trans_le q.steep
  have depth := Nat.le_ceil (Price.depth q.E)
  have count : 0 < ⌈Price.depth q.E⌉₊ :=
    Nat.ceil_pos.mpr (by unfold Price.depth; positivity)
  obtain ⟨C, B, C₁, W, pc, pb, pc₁, pw', sum, price⟩ := q.price j rq.tested
  have hc : C ≤ q.E ^ (1 / 24 : ℝ) := by linarith
  have hb : B ≤ q.E ^ (1 / 24 : ℝ) := by linarith
  have hc₁ : C₁ ≤ q.E ^ (1 / 24 : ℝ) := by linarith
  have hw : W ≤ q.E ^ (1 / 24 : ℝ) := by linarith
  have entry (y : ℝ) (hy : y ∈ Icc a b) : rowSpan y (C * q.E) ⊆ Icc l r := by
    have bound := mul_le_mul_of_nonneg_right hc pe.le
    exact (Icc_subset_Icc (sub_le_sub_left bound y) (add_le_add_right bound y)).trans
      (win.entry y hy)
  obtain ⟨angle, high, capped, tiny, gap⟩ := rq.small
  have cap : q.E ^ (-1 / 3 : ℝ) / step j ^ 2 ≤ 2 * (1 / step j ^ 2) * q.E ^ (-1 / 3 : ℝ) := by
    rw [show 2 * (1 / step j ^ 2) * q.E ^ (-1 / 3 : ℝ) =
      2 * (q.E ^ (-1 / 3 : ℝ) / step j ^ 2) by ring]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have paid := price q.P pl q.waste q.vertical q.horizontal (q.grid (direction i))
    (q.data (direction i)) (B₀ := q.B) (q.finite_long (direction i)) q.wide pw pm cap gap
    rq.energy meas along lines
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top total)
    order pa.le pt ma mb leftEnd rightEnd (mul_nonneg pk.le q.d_pos.le) angle high capped tiny
    entry count win.returns win.board lo hi
  refine paid.trans (add_le_add le_rfl ?_)
  have times := Icc_subset_Icc (leftEnd.time pl).1 (rightEnd.time pl).2
  obtain ⟨thin, resp⟩ := q.portion rq.cheap times (win.inside.trans win.half_plane)
    (win.returns.trans win.half_plane)
  have mass := (setLIntegral_le_lintegral (μ := volume) (Icc x.1 z.1 ×ˢ Icc l r) f).trans total
  have side := Price.sides_bound ps pf pe
    ((measure_mono win.returns).trans win.volume_outer) rq.flux
  have pot := Price.potential_bound pe q.slow nw q.waste hc₁ depth
  have moved := Price.movement_bound ps pf pe nw q.waste hc₁ hw rq.flux
  have jump := Price.jump_bound ps pe pf pv pw q.steep mass win.length side pot moved
  have area : 0 ≤ (diskArea 200).toReal := ENNReal.toReal_nonneg
  exact Price.uniform ps small pk pf pv area pr pt pe pw pa lo hi mass
    (Price.pair_bound pe pw area nw q.waste hb)
    (Price.phase_bound small pk pe pr pt pw pa size win.length win.short va vb)
    (Price.peak_bound pe pw area q.waste win.length thin)
    (Price.extra_bound ps pe pf pv pw jump resp)

end Board

end SquarePacking.Deficiency.WallSequence
