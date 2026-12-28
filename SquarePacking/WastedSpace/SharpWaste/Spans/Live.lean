module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Anchor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Width distortion on a restarted piece at an arbitrary anchor
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging Restart

variable {n : ℕ} {L δ s r N U e γ t : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}

/-- Compatibility of a schedule with the material velocity and waste measure. -/
structure Compatible
    (F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s)
    (Y : System) (U N e : ℝ) : Prop where
  walls : Y.wall = F.sectionEquiv
  charge : Y.cost = swept F (windowDensity P.pinwheelCompletion ∘ d.physical)
  size : Y.U = U
  threshold : Y.B = N * (e * U)

variable {F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s}
    {Y : System} {p : Restart.Piece}

theorem Compatible.width (fit : Compatible F Y U N e)
    (alive : live Y r p) (ht : t ∈ Icc p.born r) :
    F.position t p.right - F.position t p.left ∈ Icc (U / 2) (3 * U) := by
  have b := live_width (live_between alive ht)
  rw [Restart.width,fit.walls,fit.size] at b
  change F.position t p.right - F.position t p.left ∈ Icc (3 * U / 4) (9 * U / 4) at b
  exact ⟨by linarith [b.1,b.2],by linarith [b.1,b.2]⟩

theorem Compatible.swept (fit : Compatible F Y U N e) (alive : live Y r p) :
    Restart.swept F (windowDensity P.pinwheelCompletion ∘ d.physical)
      p.left p.right p.born r ≤ N * (e * U) := by
  rw [← fit.charge,← fit.threshold]
  exact alive.2.2.2

theorem live_distortion :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L δ : ℝ} (P : Packing (Fin n) L L),
    0 ≤ L → 0 < δ → δ ≤ Real.pi / 8 → ∀ {d : TransportDirection} {s U N e γ : ℝ}
      {F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s}
      {Y : System}, Compatible F Y U N e → 0 < γ → C * N * e ≤ γ / 2 →
    ∀ {p : Restart.Piece} {r : ℝ}, live Y r p → ∀ t ∈ Icc p.born r,
      let W := F.position t p.right - F.position t p.left
      ∀ u ∈ Icc p.born r, |F.position u p.right - F.position u p.left - W| ≤ γ * W := by
  obtain ⟨C,hc,estimate⟩ := width_control
  refine ⟨C,hc,?_⟩
  intro n L δ P hl hp hs d s U N e γ F Y fit pg small p r alive t ht W u hu
  let Q : Tube P.pinwheelCompletion δ :=
    ⟨d,t,rebase F t,F.position t p.left,F.position t p.right,p.born,r,0,0,0,0,0,0,id⟩
  have up : 0 < U := fit.size ▸ Y.up
  have b := estimate (P.pinwheelCompletion_disjoint hl hl) hp hs Q
    ((F.strictMono_position t).monotone alive.1.le) ht u hu
  simp only [Tube.width,Tube.budget,Q,rebase_position,rebase_swept] at b
  apply b.trans
  have cost := mul_le_mul_of_nonneg_left (fit.swept alive) hc.le
  apply cost.trans
  have wd : U / 2 ≤ W := (fit.width alive ht).1
  linarith only [mul_le_mul_of_nonneg_right small up.le,mul_le_mul_of_nonneg_left wd pg.le]

end SquarePacking.WastedSpace.SharpWaste.Spans
