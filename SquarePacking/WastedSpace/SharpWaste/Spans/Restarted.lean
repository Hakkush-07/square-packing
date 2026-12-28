module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Live
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A scaled short piece from a live interval and a trace fit

The affine fit is needed only at the anchor. The two outer walls
are the trajectories of the original schedule on the whole piece.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging Restart

theorem launched_piece :
    ∃ C > (0 : ℝ), ∀ {d : TransportDirection} {n : ℕ} {L δ : ℝ}
    (P : Packing (Fin n) L L), 0 ≤ L → 0 < δ → δ ≤ Real.pi / 8 →
    ∀ {s r U N e γ K J A ρ ξ D h k α : ℝ}
      (F : TransverseFlow (d.sectionVelocity
        (capVelocity P.pinwheelCompletion δ)) s) {Y : System},
    Compatible F Y U N e → 0 < e → 0 ≤ k → 0 < γ → γ ≤ 1 / 10 → 0 ≤ ξ →
    launchPrice K J A ρ γ ≤ D → ShortPrice K J A ρ D (3 * (k + 1)) N → 3 * k ≤ D →
    0 < h → δ ≤ h → e * U ≤ h * δ → 10 ≤ γ * (U / 2) → 3 ≤ h * (γ * (U / 2)) →
    e ≤ γ / 2 → C * N * e ≤ γ / 2 → (1 + γ) * (3 * U) * (k * e) ≤ 1 / 8 →
    α ≤ 1 → 36 * (1 + 12 * Real.pi) * α ≤ h →
    ∀ {p : Restart.Piece}, live Y r p → p.born + 2 ≤ r →
    ∀ z : Point, z.2 ∈ Icc p.born r →
      z.1 ∈ Icc (F.position z.2 p.left) (F.position z.2 p.right) →
      TraceFit P d δ (3 * U) α e z →
      ‖capField P.pinwheelCompletion δ (d.physical z)‖ ≤ k * e →
      ∃ Q, ShortTube F p.left p.right p.born r z.2 (reading P.pinwheelCompletion δ d z)
        K J A ρ ξ D h γ (e * U) k e Q := by
  obtain ⟨C,hc,dist⟩ := live_distortion
  refine ⟨C,hc,?_⟩
  intro d n L δ P hl hp hs s r U N e γ K J A ρ ξ D h k α F Y fit pe nk pg sg nf
    dp price scale ph cap rel wide slow small cost speed low accuracy p alive time z ht inside f hi
  have pu : 0 < U := fit.size ▸ Y.up
  let W := F.position z.2 p.right - F.position z.2 p.left
  have range : W ∈ Icc (U / 2) (3 * U) := fit.width alive ht
  have pw := (half_pos pu).trans_le range.1
  have width := mul_le_mul_of_nonneg_left range.1 pg.le
  simp only [launchPrice,max_le_iff] at dp
  obtain ⟨a,b,c,j,t,run⟩ := dp
  have data : Launch K J A ρ ξ D h γ (e * U) W δ :=
    ⟨pg,sg,pw,wide.trans width,slow.trans (mul_le_mul_of_nonneg_left width ph.le),
      by linarith only [width,mul_le_mul_of_nonneg_right small pu.le],
      a,b,c,j,t,run,ph,cap,rel,nf⟩
  exact direction_anchor hl hp hs F time ht alive.1.le rfl inside
    (dist P hl hp hs fit pg cost alive _ ht) (fit.swept alive) pu pe nk low range
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left range.2 (by positivity))
      (by positivity : 0 ≤ k * e)).trans speed) scale accuracy data price f hi

end SquarePacking.WastedSpace.SharpWaste.Spans
