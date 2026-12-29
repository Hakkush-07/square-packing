module

public import SquarePacking.Deficiency.WallSequence.Strips
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One width exclusion for cap and phase tests -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open WastedSpace.SharpWaste
open Filter Spans Charging WallAllocation LocalEstimates
open WallEndpoints (left right)

variable {c : ℝ} {p : ℕ → Board c} {i : Fin 4} {l b : ℝ≥0∞} {h : ℕ → ℝ≥0∞}

def Board.zone (q : Board c) (R : ℝ) (F : Finset ℤ) :=
  cells R F ∩ Icc (0 : ℝ) q.k

/-- Endpoint fit and a small loss against the middle cap use the
same sampled column. The exceptional heights may depend on it. -/
def Tested (q : Board c) (i : Fin 4) (R K α : ℝ) (F : Finset ℤ) (x : ℝ) :=
  let d := (q.E ^ (-1 / 3 : ℝ)) ^ 2
  let δ := q.E ^ (-1 / 12 : ℝ)
  let axis := across (direction i)
  (∃ X : Set ℝ, MeasurableSet X ∧ volume X ≤ ENNReal.ofReal (α * R) ∧
    WallPhase.Column q.P.pinwheelCompletion (direction i) δ d q.k K α x (q.zone R F) X) ∧
  ∃ a : ↥(q.ids axis), x ∈ labels (q.E ^ (1 / 8 : ℝ)) a ∧
    pathLoss (q.field i) (q.tubes axis a) (q.jobs axis a) (fun _ => x) ≤
      ENNReal.ofReal (step q.r * (d * R))

private theorem trace_width {ε B K E w α N C : ℝ}
    (pe : 0 < E) (pw : 0 ≤ w) (sw : w ≤ E) (pk : 0 < K) (pa : 0 < α)
    (pn : 0 < N) (pb : 0 < B) (pc : 0 < C) :
    let e := E ^ (-1 / 3 : ℝ)
    let d := e ^ 2
    let R := E / e
    let X := E / d
    B / K + C / α * (e ^ 2 + N * e) ≤ ε →
    ENNReal.ofReal (B * w / (K * d)) +
      ENNReal.ofReal ((C * E / d ^ 2 + C * E / e * (N * R)) / (α * R)) ≤
        ENNReal.ofReal (ε * X) := by
  intro e d R X tiny
  have ep : 0 < e := Real.rpow_pos_of_pos pe _
  have pd : 0 < d := sq_pos_of_pos ep
  have pr : 0 < R := div_pos pe ep
  have px : 0 < X := div_pos pe pd
  obtain ⟨rx, _, dr⟩ := units pe
  change R = e * X at rx
  change d ^ 2 * R = 1 at dr
  have dx : d * X = E := by change d * (E / d) = E; field_simp
  have er : e * R = E := by change e * (E / e) = E; field_simp
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans _ (mul_le_mul_of_nonneg_right tiny px.le)
  rw [add_mul, mul_assoc (C / α), add_mul (e ^ 2), mul_assoc N e, ← rx]
  apply add_le_add
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sw pb.le)
      (by positivity : 0 ≤ K * d)).trans_eq (by unfold X; field_simp)
  · change (C * E / d ^ 2 + C * E / e * (N * R)) / (α * R) ≤ C / α * (d * X + N * R)
    rw [dx, add_div, mul_add]
    apply add_le_add
    · field_simp
      exact dr.ge
    · field_simp
      exact er.ge

/-- K is fixed before the accuracy α is requested. For every fixed α
the second width term is o(X), uniformly over at most N cells. -/
theorem Limits.traces (f : Limits p i l b h) (pc : 0 < c) {ε N : ℝ} (pe : 0 < ε) (pn : 0 < N) :
    ∃ K > (0 : ℝ), ∀ {α : ℝ}, 0 < α → α ≤ 1 / 4 → ∀ᶠ n in atTop,
      let q := p n
      let e := q.E ^ (-1 / 3 : ℝ)
      let R := q.E / e
      let X := q.E / e ^ 2
      ∀ F : Finset ℤ, (F.card : ℝ) ≤ N →
        ∃ B : Set ℝ, MeasurableSet B ∧ volume B ≤ ENNReal.ofReal (ε * X) ∧
          ∀ x ∈ Icc (0 : ℝ) q.k, x ∉ B → Tested q i R K α F x := by
  obtain ⟨B, pb, lines⟩ := WallPhase.sample_lines
  obtain ⟨K, pk, width⟩ := width_scale (half_pos pe) pb
  refine ⟨K, pk, ?_⟩
  intro α pa sa
  obtain ⟨C, cost, test⟩ := lines pa sa
  have lim := (((small_power.pow 2).add (small_power.const_mul N)).const_mul
    (C / α)).const_add (B / K)
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at lim
  have grow := f.scale_limit pc
  filter_upwards [grow.eventually (admissible pa zero_lt_one 1 (K + 1)),
    grow.eventually (lim.eventually (ge_mem_nhds width)), f.small (half_pos pe)]
    with n sizes tiny small
  intro q e R X F card
  obtain ⟨_, ep, se, _, cut, angle, _, large, narrow, fit⟩ := sizes
  rw [one_mul] at large
  have pl : 0 ≤ (q.k : ℝ) := Nat.cast_nonneg _
  have pr : 0 < R := div_pos q.positive ep
  have px : 0 < X := div_pos q.positive (sq_pos_of_pos ep)
  have area : volume (q.zone R F) ≤ ENNReal.ofReal (N * R) := by
    apply (measure_mono inter_subset_left).trans
    rw [cells_volume pr]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right card pr.le)
  obtain ⟨U, mu, wu, keep⟩ := test q.P pl q.waste ep se large cut angle pk (mul_pos pa pr)
    (mul_pos pn pr).le narrow fit (direction i) ((cells_measurable R F).inter measurableSet_Icc)
    inter_subset_right area
  obtain ⟨T, mt, wt, good⟩ := (q.cut (across (direction i))).columns
  refine ⟨U ∪ T, mu.union mt, (measure_union_le ..).trans ?_, fun x hx out =>
    ⟨keep x hx (fun h => out (.inl h)), good x hx (fun h => out (.inr h))⟩⟩
  have a := wu.trans (trace_width q.positive (q.P.waste_nonneg pl pl) q.waste pk pa pn pb cost tiny)
  have b := wt.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right small px.le))
  refine (add_le_add a b).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end SquarePacking.Deficiency.WallSequence
