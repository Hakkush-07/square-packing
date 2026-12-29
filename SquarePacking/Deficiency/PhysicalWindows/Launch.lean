module

public import SquarePacking.Deficiency.PhysicalWindows.Rails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Launching short steps with a nonzero change of potential -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.PhysicalWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ} {Q : Tube tile δ}

variable {U H b ξ M k N e C V R : ℝ}

/-- Tests on the scale and test function only. The constant V bounds the
shape of the weight. C is a fixed bound on flow distortion per unit cost. -/
structure Shape (Q : Tube tile δ) (U H b ξ V N C e : ℝ) : Prop extends Step Q U H where
  duration : 5 ≤ H
  span_pos : 0 < U
  positive : 0 ≤ b
  small : b ≤ e * δ
  angle : δ ≤ e
  floor : ξ * b ≤ Q.floor
  wide : 12 ≤ Q.D
  gap : Q.D + C * (N * b) ≤ U
  weight : ∃ B, Kernel Q.w Q.D Q.M Q.L B ∧ Q.D * B ≤ e
  change : Q.L ≤ e
  ratio : Q.D ≤ V * Q.M
  slope_bound : Q.D * Q.L ≤ V

def active (Q : Tube tile δ) (b M N cap : ℝ) (s : ℝ → ℝ) : Prop :=
  Q.budget ≤ N * b ∧ value Q s M cap Q.r ≠ value Q s M cap Q.l

theorem Shape.anchor (g : Shape Q U H b ξ V N C e) : Q.anchor ∈ Icc Q.l Q.r := by
  rw [g.start, g.stop]
  exact ⟨le_rfl, by linarith [g.duration]⟩

theorem Shape.order (g : Shape Q U H b ξ V N C e) : Q.a < Q.b :=
  sub_pos.mp (g.width.symm ▸ g.span_pos : 0 < Q.b - Q.a)

theorem Shape.time (g : Shape Q U H b ξ V N C e) : Q.l + 5 ≤ Q.r := by
  rw [g.stop]
  exact add_le_add_right g.duration _

theorem Shape.basic (g : Shape Q U H b ξ V N C e)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (px : 0 < ξ) (pc : 0 < C)
    (dist : distortion Q ≤ C * Q.budget) (keep : Q.budget ≤ N * b) : Q.Basic := by
  obtain ⟨_, W, _⟩ := g.weight
  refine ⟨g.order.le, by linarith [g.time], g.anchor, W.toPadded, g.wide,
    room hd hp hs g.order.le g.anchor ?_, ?_, (mul_nonneg px.le g.positive).trans g.floor, ?_⟩
  · rw [g.width]
    exact (add_le_add le_rfl (dist.trans (mul_le_mul_of_nonneg_left keep pc.le))).trans g.gap
  · intro t _
    rw [g.slope, abs_zero, mul_zero]
    norm_num
  rw [g.transform]
  exact fun _ _ => le_rfl

/-- The tolerance and tilt bound are uniform in the packing and in the
two offsets. The input slope used for detecting activity can be arbitrary. -/
theorem short_launch :
    ∃ C > (0 : ℝ), ∀ {K J ρ η κ ξ V M N k A : ℝ},
      0 < K → 0 < J → 0 < ρ → 0 < η → 0 < κ → 0 < ξ → 0 < V →
      0 < M → 0 < N → 0 < k → 0 < A →
    ∃ R > (0 : ℝ), ∃ e > (0 : ℝ),
    ∀ {ι : Type} {tile : ι → UnitSquare} {δ U H b cap : ℝ} (Q : Tube tile δ),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      0 < δ → δ ≤ Real.pi / 8 → Shape Q U H b ξ V N C e →
      cap * U ≤ k * b → ∀ s, active Q b M N cap s →
      Q.tilt A ≤ R * b ∧ Q.tilt A ≤ δ / 2 ∧
      ∀ χ : ℝ → ℝ, Measurable χ → (∀ x, χ x ∈ Icc 0 1) → (∀ x ∈ Icc 0 (R * b), χ x = 1) →
        ShortInput Q K J ρ η κ (Q.l + 2) (Q.r - 3) (along Q χ) := by
  obtain ⟨C, pc, dist⟩ := distortion_le
  obtain ⟨B, pb, mass⟩ := translated_change
  obtain ⟨Z, pz, launch⟩ := short_input
  refine ⟨C, pc, ?_⟩
  intro K J ρ η κ ξ V M N k A pK pJ pr pt pk px pv pm pn pk' pa
  let R := V + 2 * k * M + (2 * B + K + J + Z + A) * N
  have pR : 0 < R := by unfold R; positivity
  have vr : V ≤ R := by unfold R; exact
    (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨e, pe, input⟩ := launch pK pJ pr pt pk px pR
  refine ⟨R, pR, min e (1 / (2 * R)), by positivity, ?_⟩
  intro ι tile δ U H b cap Q hd hp hs g bound s keep
  have data := g.basic hd hp hs px pc (dist Q hd hp hs g.order.le
    (g.anchor.1.trans g.anchor.2)) keep.1
  have tilt := tilt_of_change Q pm g.order (div_nonneg data.floor data.weight.pos.le) g.start
    (mass Q hd hp hs g.order.le (by linarith [g.time]) g.anchor Q.r ⟨by linarith [g.time], le_rfl⟩)
    keep.2
  rw [g.width, ← mul_assoc] at tilt
  have budget (X : ℝ) (x : 0 ≤ X) (y : X ≤ K + J + Z + A) : Q.tilt X ≤ R * b := by
    unfold Tube.tilt R
    have t := mul_le_mul_of_nonneg_right bound pm.le
    have u := mul_le_mul_of_nonneg_left keep.1 (show 0 ≤ 2 * B + X by positivity)
    linarith only [tilt, t, u, mul_le_mul_of_nonneg_right y (mul_nonneg pn.le g.positive),
      mul_nonneg pv.le g.positive]
  have ax := budget A pa.le (by linarith)
  have rel := g.small.trans (mul_le_mul_of_nonneg_right (min_le_right ..) hp.le)
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at rel
  refine ⟨ax, ax.trans (by linarith), ?_⟩
  obtain ⟨T, W, cost⟩ := g.weight
  have le := min_le_left e (1 / (2 * R))
  intro χ meas range flat
  exact input Q hd hp hs data W (g.ratio.trans (mul_le_mul_of_nonneg_right vr W.pos.le))
    (g.slope_bound.trans vr) (g.change.trans le) (cost.trans le) (g.angle.trans le)
    g.positive (g.small.trans (mul_le_mul_of_nonneg_right le hp.le)) g.floor
    (budget _ (by positivity) (by linarith)) χ meas range flat _ _ le_rfl
    (by linarith [g.time]) le_rfl

end SquarePacking.Deficiency.PhysicalWindows
