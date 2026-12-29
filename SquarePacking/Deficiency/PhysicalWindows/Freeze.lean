module

public import SquarePacking.Deficiency.PhysicalWindows.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Freezing the short slope at the initial section -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.PhysicalWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ} {Q : Tube tile δ}

variable {K J ρ η κ U H b ξ V N M cap C e p : ℝ}

def frozen (Q : Tube tile δ) (_ : ℝ) := reference Q Q.l

theorem freeze {D : ℝ}
    (input : ShortInput Q K J ρ η (κ / 2) (Q.l + 2) (Q.r - 3) (reference Q))
    (osc : ∀ t ∈ Icc Q.l Q.r, Q.M * |reference Q t - reference Q Q.l| ≤ D)
    (room : 64 * D ≤ κ * ρ * Q.floor) :
    ShortInput Q K J ρ η κ (Q.l + 2) (Q.r - 3) (frozen Q) := by
  obtain ⟨data, left, order, right, read⟩ := input
  refine ⟨data, left, order, right, ?_⟩
  intro t ht
  obtain ⟨A, small, fit⟩ := read t ht
  refine ⟨D + A, by linarith, ?_⟩
  intro h p i j f g rows
  apply (abs_sub_le _ (Q.M * reference Q (t + 1 / 8)) _).trans
  refine add_le_add ?_ (fit rows)
  rw [abs_sub_comm, ← mul_sub, abs_mul, abs_of_pos data.weight.pos]
  exact osc _ ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem Shape.mono (g : Shape Q U H b ξ V N C e) {e' : ℝ} (le : e ≤ e') (hp : 0 < δ) :
    Shape Q U H b ξ V N C e' := by
  obtain ⟨B, W, cost⟩ := g.weight
  exact { g with
    small := g.small.trans (mul_le_mul_of_nonneg_right le hp.le)
    angle := g.angle.trans le
    change := g.change.trans le
    weight := ⟨B, W, cost.trans le⟩ }

/-- First fix the tolerated cost p per unit of swept waste. The
required inverse width and angle tolerance can then be made small
uniformly. No minimum Jacobian is needed. -/
theorem frozen_input :
    ∃ C > (0 : ℝ), ∀ {K J ρ η κ ξ V M N k p : ℝ},
      0 < K → 0 < J → 0 < ρ → 0 < η → 0 < κ → 0 < ξ → 0 < V →
      0 < M → 0 < N → 0 < k → 0 < p →
    ∃ e > (0 : ℝ),
    ∀ {ι : Type} {tile : ι → UnitSquare} {δ U H b cap : ℝ} (Q : Tube tile δ),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      0 < δ → δ ≤ slopeCutoffAngle → Shape Q U H b ξ V N C e → Smooth Q U V →
      1 / U ≤ e → cap * U ≤ k * b → active Q b M N cap (reference Q) →
      ShortInput Q K J ρ η κ (Q.l + 2) (Q.r - 3) (frozen Q) ∧
        Q.M * |reference Q Q.r - reference Q Q.l| ≤ p * Q.budget := by
  obtain ⟨Z, A, pz, pa, move⟩ := slope_change
  obtain ⟨C, pc, launch⟩ := short_launch
  refine ⟨C, pc, ?_⟩
  intro K J ρ η κ ξ V M N k p pK pJ pr pt pk px pv pm pn pk' pp
  obtain ⟨_, _, e, pe, input⟩ := launch pK pJ pr pt (half_pos pk) px pv pm pn pk' pa
  let q := min p (κ * ρ * ξ / (64 * N))
  have pq : 0 < q := by unfold q; positivity
  let X := (1 + V ^ 2) * V * Z
  have Xp : 0 < X := by unfold X; positivity
  let a := min e (q / (2 * X))
  have au : a ≤ e := min_le_left ..
  have small := (le_div_iff₀ (by positivity : 0 < 2 * X)).mp
    (show a ≤ q / (2 * X) from min_le_right ..)
  refine ⟨a, by unfold a; positivity, ?_⟩
  intro ι tile δ U H b cap Q hd hp hs g smooth inv bound keep
  have hs' : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  obtain ⟨_, low, fit⟩ := input Q hd hp hs' (g.mono au hp) bound _ keep
  have read := fit (fun _ => 1) measurable_const (fun _ => ⟨zero_le_one, le_rfl⟩) (fun _ _ => rfl)
  have nb := budget_nn Q (g.anchor.1.trans g.anchor.2)
  have osc (t : ℝ) (ht : t ∈ Icc Q.l Q.r) :
      Q.M * |reference Q t - reference Q Q.l| ≤ q * Q.budget := by
    rw [← g.start]
    apply (move Q hd hp hs read.1.toBasic g.span_pos g.width pv smooth low t ht).trans
    apply mul_le_mul_of_nonneg_right _ nb
    change X * _ ≤ q
    have h : 1 / U + Q.tilt A ≤ a * 2 := by linarith [g.angle]
    exact (mul_le_mul_of_nonneg_left h Xp.le).trans (by linarith)
  refine ⟨freeze read osc ?_, (osc _ ⟨by linarith [g.time], le_rfl⟩).trans
    (mul_le_mul_of_nonneg_right (min_le_left ..) nb)⟩
  have qr := (le_div_iff₀ (by positivity : 0 < 64 * N)).mp
    (show q ≤ κ * ρ * ξ / (64 * N) from min_le_right ..)
  linarith only [mul_le_mul_of_nonneg_left keep.1 pq.le, mul_le_mul_of_nonneg_right qr g.positive,
    mul_le_mul_of_nonneg_left g.floor (mul_pos pk pr).le]

end SquarePacking.Deficiency.PhysicalWindows
