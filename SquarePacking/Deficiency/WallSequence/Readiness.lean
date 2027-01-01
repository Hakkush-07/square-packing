module

public import SquarePacking.Deficiency.WallSequence.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The eventual size and flux conditions -/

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

theorem Price.At.below {E f g : ℕ → ℝ} {i j : ℤ} {a b : ℝ}
    (h : Price.At E f i a) (t : Price.At E g j b) (p : ∀ k, 0 < E k)
    (top : Tendsto E atTop atTop) (lt : i < j) (pb : 0 < b) :
    ∀ᶠ k in atTop, f k ≤ g k := by
  have z := h.raise top j lt
  filter_upwards [z.eventually (gt_mem_nhds (half_pos pb)),
    t.eventually (lt_mem_nhds (half_lt_self pb))]
    with k ha hb
  exact (div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos (p k) _)).mp (ha.le.trans hb.le)

namespace Limits

open Price

/-- The cap in the jump estimate is paid on the entire plane. The cost
of angles below the first band is absorbed using the original height. -/
theorem energy (f : Limits p i l b h) (pc : 0 < c) :
    ∀ᶠ k in atTop,
      let q := p k
      let δ := q.E ^ (-1 / 12 : ℝ)
      let v := q.E ^ (-1 / 8 : ℝ)
      (∫⁻ z, ENNReal.ofReal (min ‖capField q.P.pinwheelCompletion δ z‖ (v ^ 2) ^ 2)) ≤
        ENNReal.ofReal (q.E ^ (1 / 24 : ℝ) * q.E ^ 2 * v) := by
  obtain ⟨C, pcost, moment⟩ := Rectangle.lower_moments
  have top := f.scale_limit pc
  filter_upwards [top.eventually (eventually_ge_atTop 1), f.angle pc,
    f.board_limit.eventually ((Rectangle.height_error pc).eventually (ge_mem_nhds zero_lt_one)),
    top.eventually ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 24)).eventually
      (eventually_ge_atTop (2 * C)))] with k large hs small cost
  intro q δ v
  have pe := q.positive
  have hp : 0 < δ := Real.rpow_pos_of_pos pe _
  have pv : 0 < v := Real.rpow_pos_of_pos pe _
  have extra : q.E + Real.sqrt q.height ≤ q.E * Real.sqrt q.E := by
    rw [← div_le_one (by positivity : 0 < q.E * Real.sqrt q.E), q.scale]
    exact small
  have absorb : q.E * Real.sqrt q.E ≤ q.E ^ 2 * v := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_two]
    calc
      _ = q.E ^ (1 + 1 / 2 : ℝ) := by rw [Real.rpow_add pe, Real.rpow_one]
      _ ≤ q.E ^ (2 + -1 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le large (by norm_num)
      _ = _ := Real.rpow_add pe _ _
  rw [(q.extension.fields hp hs).1]
  have raw := (moment q.original q.fits (q.extension.waste.symm.le.trans q.waste)
    pe hp hs pv).2 (fun z => min ‖capField q.original.pinwheelCompletion δ z‖ (v ^ 2))
      (fun _ => ⟨le_min (norm_nonneg _) (sq_nonneg _), min_le_left ..⟩) (fun _ _ => min_le_right ..)
  apply raw.trans
  apply ENNReal.ofReal_le_ofReal
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right cost (sq_nonneg q.E)) pv.le)
  linarith only [mul_le_mul_of_nonneg_left (extra.trans absorb) pcost.le]

private theorem small_scales {E ω : ℕ → ℝ} (px : ∀ k, 0 < E k)
    (top : Tendsto E atTop atTop) (shrink : Tendsto ω atTop (𝓝 0)) (K : ℝ) (j : ℕ) :
    ∀ᶠ k in atTop,
      let x := E k
      let e := x ^ (-1 / 3 : ℝ)
      let H := e / step j ^ 2
      let v := x ^ (-1 / 8 : ℝ)
      K * e ^ 2 ≤ x ^ (-1 / 12 : ℝ) ∧ 3 * (K * e ^ 2) ≤ x ^ (-1 / 2 : ℝ) ∧
        K * e ^ 2 ≤ H / 2 ∧ H ≤ 1 / 2 ∧
        2 * (1 / step j ^ 2) * e + ω k * e ≤ v ^ 2 := by
  have ps := step_pos j
  have e := At.power px (-48) (r := -1 / 3) (by norm_num)
  have δ := At.power px (-12) (r := -1 / 12) (by norm_num)
  have μ := At.power px (-72) (r := -1 / 2) (by norm_num)
  have v := At.power px (-18) (r := -1 / 8) (by norm_num)
  have H := e.over (step j ^ 2)
  have kd := (e.sq px).scale K
  have cap := e.scale (2 * (1 / step j ^ 2) + 1)
  filter_upwards [kd.below δ px top (by decide) zero_lt_one,
    (kd.scale 3).below μ px top (by decide) zero_lt_one,
    kd.below (H.over 2) px top (by decide) (by positivity),
    H.below (At.const E (1 / 2)) px top (by decide) (by norm_num),
    cap.below (v.sq px) px top (by decide) (by norm_num),
    shrink.eventually (ge_mem_nhds zero_lt_one)]
    with k small high capped tiny gap atMost
  refine ⟨small, high, capped, tiny, le_trans ?_ gap⟩
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right atMost (Real.rpow_pos_of_pos (px k) _).le)

theorem ready (f : Limits p i l b h) (pc : 0 < c) (K : ℝ) (j : ℕ) :
    ∃ F > (0 : ℝ), ∀ᶠ k in atTop, (p k).Ready i j K F := by
  obtain ⟨F, pf, bound⟩ := total_flux
  refine ⟨F, pf, ?_⟩
  let E := fun k => (p k).E
  have top : Tendsto E atTop atTop := f.scale_limit pc
  have px : ∀ k, 0 < E k := fun k => (p k).positive
  filter_upwards [f.grows.eventually (eventually_ge_atTop j), f.bound j, f.energy pc,
    small_scales px top (step_limit.comp f.grows) K j] with k hj cheap cap small
  exact ⟨hj, cheap, cap, (p k).flow pf bound j (across (direction i)), small⟩

/-- The entry buffer and the extra return heights fit in either of
the two margins of size ρ²R/4. The physical interval also allows a
unit boundary layer and a phase test of width 1/d. -/
theorem margins (f : Limits p i l b h) (pc : 0 < c) (j : ℕ) {ρ : ℝ} (pr : 0 < ρ) :
    ∀ᶠ k in atTop,
      let q := p k
      q.E ^ (1 / 24 : ℝ) * q.E ≤ ρ ^ 2 / 4 * q.radius ∧
      ((⌈Price.depth q.E⌉₊ : ℝ) + 1) * q.shift j ≤ ρ ^ 2 / 4 * q.radius ∧
      1 + 1 / q.d ≤ ρ / 2 * q.radius := by
  let E := fun k => (p k).E
  have top : Tendsto E atTop atTop := f.scale_limit pc
  have px : ∀ k, 0 < E k := fun k => (p k).positive
  have entry := (At.power px 6 (r := 1 / 24) (by norm_num)).mul (At.full px) px
  have e := At.power px (-48) (r := -1 / 3) (by norm_num)
  have inv := (At.const E 1).div (e.sq px) px (by norm_num)
  have outside := ((At.const E 1).raise top 96 (by decide)).add inv
  have R := radius_order px
  have room := R.scale (ρ ^ 2 / 4)
  have ret := reach_limit px top (step j)
  have tiny := ret.eventually (gt_mem_nhds (by positivity : 0 < ρ ^ 2 / 4 / 2))
  have rr := room.eventually (lt_mem_nhds
    (by linarith [sq_pos_of_pos pr] : ρ ^ 2 / 4 / 2 < ρ ^ 2 / 4 * 1))
  filter_upwards [entry.below room px top (by decide) (by positivity), tiny, rr,
    outside.below (R.scale (ρ / 2)) px top (by decide) (by positivity)] with k start a b endRoom
  let q := p k
  have ok := (div_le_div_iff_of_pos_right
    (Real.rpow_pos_of_pos (px k) ((192 : ℤ) / (144 : ℝ)))).mp (le_trans a.le b.le)
  have pd : 0 < Price.depth q.E := by unfold Price.depth; exact Real.rpow_pos_of_pos q.positive _
  have ph : 0 < q.shift j := div_pos (pow_pos (step_pos j) _) q.d_pos
  exact ⟨start, (mul_le_mul_of_nonneg_right
    (show (⌈Price.depth q.E⌉₊ : ℝ) + 1 ≤ Price.depth q.E + 2 by
      linarith [Nat.ceil_lt_add_one pd.le]) ph.le).trans ok, endRoom⟩

end Limits

end SquarePacking.Deficiency.WallSequence
