module

public import SquarePacking.Finite.SevenDeletions.Boundary
public import SquarePacking.Finite.SevenDeletions.Projection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Moving tiles at a nonintegral side

A tilted square turns slightly in the direction which reduces its coordinate
spans. An aligned one moves by ε in each coordinate and turns by ε radians.
Its half-span grows by at most ε/2, so it strictly leaves the chosen support
line. The same choice at both ends of a unit interval resolves edge contacts.
-/

@[expose] public section
noncomputable section

open Set Real Filter
open scoped Topology

namespace SquarePacking.Finite.SevenDeletions
namespace Perturbation
open Projection

def ε (m : ℕ) : ℝ := 1 / (m + 1 : ℝ)

private theorem pos (m) : 0 < ε m := by unfold ε; positivity

private theorem small : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def span (θ : ℝ) := (|cos θ| + |sin θ|) / 2

private theorem axis_radius {v : Point} (hv : Axis v) (θ : ℝ) : radius θ v = span θ := by
  rcases hv with rfl | rfl <;> simp [radius, span, add_comm]

def turn (θ : ℝ) (m : ℕ) :=
  if span (θ + ε m) < span θ then θ + ε m else θ - ε m

/-- The two opposite turns stay in the original quadrant for large m. -/
private theorem abs_sum {f g : ℕ → ℝ} {x : ℝ} (hx : x ≠ 0)
    (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 x))
    (h : ∀ m, f m + g m = 2 * x * cos (ε m)) :
    ∀ᶠ m in atTop, |f m| + |g m| = 2 * |x| * cos (ε m) := by
  rcases hx.lt_or_gt with hn | hp
  · filter_upwards [hf.eventually (gt_mem_nhds hn), hg.eventually (gt_mem_nhds hn)] with m ha hb
    rw [abs_of_neg ha, abs_of_neg hb, abs_of_neg hn]
    linarith [h m]
  · filter_upwards [hf.eventually (lt_mem_nhds hp), hg.eventually (lt_mem_nhds hp)] with m ha hb
    rw [abs_of_pos ha, abs_of_pos hb, abs_of_pos hp, h m]

private theorem tendsto_plus (θ : ℝ) : Tendsto (fun m => θ + ε m) atTop (𝓝 θ) := by
  simpa using (tendsto_const_nhds (x := θ)).add small

private theorem tendsto_minus (θ : ℝ) : Tendsto (fun m => θ - ε m) atTop (𝓝 θ) := by
  simpa using (tendsto_const_nhds (x := θ)).sub small

private theorem tendsto_turn (θ : ℝ) : Tendsto (turn θ) atTop (𝓝 θ) := by
  intro s hs
  change ∀ᶠ m in atTop, turn θ m ∈ s
  filter_upwards [(tendsto_plus θ).eventually hs, (tendsto_minus θ).eventually hs] with m hp hn
  unfold turn
  split <;> assumption

private theorem shrink {q : UnitSquare} (ht : Tilted q) :
    ∀ᶠ m in atTop, span (turn q.angle m) < span q.angle := by
  have h₁ := tendsto_plus q.angle
  have h₂ := tendsto_minus q.angle
  have hs := abs_sum ht.1 ((continuous_sin.tendsto _).comp h₁) ((continuous_sin.tendsto _).comp h₂)
    (fun m => by simp only [Function.comp_apply, sin_add, sin_sub]; ring)
  have hc := abs_sum ht.2 ((continuous_cos.tendsto _).comp h₁) ((continuous_cos.tendsto _).comp h₂)
    (fun m => by simp only [Function.comp_apply, cos_add, cos_sub]; ring)
  filter_upwards [hs, hc, small.eventually (gt_mem_nhds pi_pos)] with m hsin hcos hp
  have h : cos (ε m) < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl hp.le (pos m)
  have hlt := mul_lt_mul_of_pos_left h (add_pos (abs_pos.mpr ht.2) (abs_pos.mpr ht.1))
  simp only [Function.comp_apply] at hsin hcos
  unfold turn
  split
  · assumption
  · unfold span at *
    linarith

private theorem aligned_turn {q : UnitSquare} (ht : ¬ Tilted q) :
    span q.angle = 1/2 ∧ ∀ᶠ m in atTop,
      (sin (q.angle + ε m) ≠ 0 ∧ cos (q.angle + ε m) ≠ 0) ∧
      span (q.angle + ε m) ≤ 1/2 + ε m / 2 := by
  have he := sin_sq_add_cos_sq q.angle
  have cases : (sin q.angle = 0 ∧ |cos q.angle| = 1) ∨
      (cos q.angle = 0 ∧ |sin q.angle| = 1) := by
    by_cases hs : sin q.angle = 0
    · exact .inl ⟨hs, by simpa [hs, sq_eq_one_iff, abs_eq (by norm_num : (0:ℝ) ≤ 1)] using he⟩
    · have hc : cos q.angle = 0 := by_contra fun hn => ht ⟨hs, hn⟩
      exact .inr ⟨hc, by simpa [hc, sq_eq_one_iff, abs_eq (by norm_num : (0:ℝ) ≤ 1)] using he⟩
  constructor
  · rcases cases with ⟨hs,hc⟩ | ⟨hc,hs⟩ <;> simp [span, hs, hc]
  filter_upwards [small.eventually (gt_mem_nhds (show 0 < π/2 by linarith [pi_pos]))] with m hp
  have sn := (sin_pos_of_pos_of_lt_pi (pos m) (by linarith [pi_pos])).ne'
  have cs := (cos_pos_of_mem_Ioo (x := ε m) ⟨by linarith [pi_pos, pos m], hp⟩).ne'
  have le : |sin (ε m)| ≤ ε m := abs_sin_le_abs.trans_eq (abs_of_pos (pos m))
  rcases cases with ⟨hs,hc⟩ | ⟨hc,hs⟩
  · have hn : cos q.angle ≠ 0 := abs_pos.mp (by linarith)
    simp [span, sin_add, cos_add, hs, hn, sn, cs, abs_mul, hc]
    linarith [abs_cos_le_one (ε m)]
  · have hn : sin q.angle ≠ 0 := abs_pos.mp (by linarith)
    simp [span, sin_add, cos_add, hc, hn, sn, cs, abs_mul, hs]
    linarith [abs_cos_le_one (ε m)]

open scoped Classical in
/-- The translation is the opposite of the motion of a test point in
the ordinary one-sided argument. -/
def move (L : ℝ) (m : ℕ) (q : UnitSquare) : UnitSquare :=
  if Tilted q then ⟨q.center, turn q.angle m⟩ else
    ⟨(q.center.1 - step L (q.center.1 - 1/2) m,
      q.center.2 - step L (q.center.2 - 1/2) m), q.angle + ε m⟩

private theorem limits (L : ℝ) (q : UnitSquare) :
    Tendsto (fun m => (move L m q).center) atTop (𝓝 q.center) ∧
    Tendsto (fun m => (move L m q).angle) atTop (𝓝 q.angle) := by
  by_cases ht : Tilted q
  · simp only [move, ite_eq_left ht]
    exact ⟨tendsto_const_nhds, tendsto_turn _⟩
  simp only [move, ite_eq_right ht]
  have h (c : ℝ) : Tendsto (fun m => c - step L (c - 1/2) m) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).sub (step_zero L (c - 1/2))
  exact ⟨(h q.center.1).prodMk_nhds (h q.center.2), tendsto_plus _⟩

theorem projection_limits (L : ℝ) (q : UnitSquare) (v : Point) :
    Tendsto (fun m => lower (move L m q) v) atTop (𝓝 (lower q v)) ∧
    Tendsto (fun m => upper (move L m q) v) atTop (𝓝 (upper q v)) := by
  obtain ⟨hc, ha⟩ := limits L q
  have h₁ : Continuous (coord v) := by unfold coord; fun_prop
  have h₂ : Continuous (fun θ => radius θ v) := by unfold radius; fun_prop
  have h := (h₁.tendsto _).comp hc
  have k := (h₂.tendsto _).comp ha
  exact ⟨h.sub k, h.add k⟩

private theorem tilted (L : ℝ) (q : UnitSquare) :
    ∀ᶠ m in atTop, Tilted (move L m q) := by
  by_cases ht : Tilted q
  · have ha := (limits L q).2
    exact (((continuous_sin.tendsto _).comp ha).eventually (eventually_ne_nhds ht.1)).and
      (((continuous_cos.tendsto _).comp ha).eventually (eventually_ne_nhds ht.2))
  · filter_upwards [(aligned_turn ht).2] with m hm
    rw [move, ite_eq_right ht]
    exact hm.1

/-- In an axis projection, the fractional part of the contact selects the
side that must withdraw. This applies to both interior and wall contacts. -/
theorem withdraw (L : ℝ) (q : UnitSquare) {v : Point} (hv : Axis v) :
    ∀ᶠ m in atTop,
      (Int.fract (lower q v) ≠ Int.fract L → lower q v < lower (move L m q) v) ∧
      (Int.fract (upper q v) = Int.fract L → upper (move L m q) v < upper q v) := by
  by_cases ht : Tilted q
  · filter_upwards [shrink ht] with m hm
    simp only [upper, lower, move, ite_eq_left ht, axis_radius hv]
    exact ⟨fun _ => sub_lt_sub_left hm _, fun _ => add_lt_add_right hm _⟩
  obtain ⟨he, ha⟩ := aligned_turn ht
  filter_upwards [ha] with m hm
  have eq : coord v (move L m q).center =
      coord v q.center - step L (coord v q.center - 1/2) m := by
    rcases hv with rfl | rfl <;> simp [move, ht, coord]
  have same : Int.fract (coord v q.center + 1/2) = Int.fract (coord v q.center - 1/2) := by
    rw [show coord v q.center + 1/2 = coord v q.center - 1/2 + 1 by ring, Int.fract_add_one]
  simp only [upper, lower, eq, axis_radius hv, he, same]
  simp only [move, ite_eq_right ht]
  constructor
  · intro hn
    rw [step, ite_eq_right hn]
    change _ < _ - -ε m - _
    linarith [pos m, hm.2]
  · intro hp
    rw [step, ite_eq_left hp]
    change _ - ε m + _ < _
    linarith [pos m, hm.2]

/-- At the lower wall 0 and the upper wall L the selected directions point
inward exactly because L is nonintegral. -/
theorem fits {L : ℝ} (hL : Int.fract L ≠ 0) {q : UnitSquare}
    (inside : q.closedTile ⊆ rect L L) :
    ∀ᶠ m in atTop, (move L m q).closedTile ⊆ rect L L ∧ Tilted (move L m q) := by
  have axis (v : Point) (hv : Axis v) :
      ∀ᶠ m in atTop, 0 ≤ lower (move L m q) v ∧ upper (move L m q) v ≤ L := by
    obtain ⟨lo, hi⟩ := contained.mp inside v hv
    obtain ⟨hl, hh⟩ := projection_limits L q v
    apply Eventually.and
    · rcases lo.eq_or_lt with he | hp
      · filter_upwards [withdraw L q hv] with m hm
        exact he.le.trans (hm.1 (by rw [← he, Int.fract_zero]; exact hL.symm)).le
      · exact (hl.eventually (lt_mem_nhds hp)).mono fun _ h => h.le
    · rcases hi.eq_or_lt with he | hp
      · filter_upwards [withdraw L q hv] with m hm
        exact (hm.2 (congrArg Int.fract he)).le.trans he.le
      · exact (hh.eventually (gt_mem_nhds hp)).mono fun _ h => h.le
  filter_upwards [axis (1, 0) (.inl rfl), axis (0, 1) (.inr rfl), tilted L q] with m hx hy ht
  refine ⟨contained.mpr ?_, ht⟩
  rintro v (rfl | rfl)
  · exact hx
  · exact hy

end Perturbation
end SquarePacking.Finite.SevenDeletions
