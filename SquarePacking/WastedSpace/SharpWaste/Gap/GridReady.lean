module

public import SquarePacking.WastedSpace.SharpWaste.Gap.GridCrossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Compatibility of the physical grid and transport estimates on the same boards -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans

namespace CoverGrid

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}
    {L γ D H W A : ℝ} {N k : ℕ} {c : ℕ → ℝ}

open Filter Real

def velocity (a x : ℝ) := 8 * √(2 * a) / x ^ 6

/-- The width of one column, its vertical padding and the overlap
parameter work for all chains of the indicated length on a given board. -/
structure Ready {n : ℕ} (P : Packing (Fin n) L L)
    (δ x p a S η τ radius err W H : ℝ) (d k : ℕ) : Prop where
  size : Size L (velocity a x) H W (radius * x ^ 12) (x ^ 11) (1 / x ^ 2)
    (x ^ 12 / (d * a)) ((S + 1) * x ^ 24) k
  small : velocity a x ≤ 1 / 4
  tilt : 4 * p ≤ velocity a x
  edges : ∀ (span : ℝ) (n : ℕ), span ≤ (S + 1) * x ^ 24 →
    n * (1 / (d : ℝ)) ≤ 2 * (a / x ^ 12 * (S * x ^ 24)) →
    2 * (velocity a x * (span + 2 * (velocity a x * L) + n * (4 * H))) ≤ err * x ^ 24
  transport : ∀ clip ≤ (1 : ℝ), ∀ n : ℕ, n * (1 / (d : ℝ)) ≤ 2 * (a / x ^ 12 * (S * x ^ 24)) →
    BandMesh.transportCost P δ (η * x ^ 24) (τ * x ^ 12) p (4 * a / x ^ 12)
      clip (4 * ((k : ℝ) + 1)) (Finset.range n) ≤ ENNReal.ofReal (err * x ^ 24)

theorem grid_ready {a S B err radius : ℝ} {d : ℕ}
    (pa : 0 < a) (ps : 0 < S) (nw : 0 ≤ B) (pe : 0 < err) (pd : 0 < d)
    (fine : 1 ≤ d * a) (pr : 1 ≤ radius) :
    ∃ k : ℕ, ∀ᶠ stride : ℕ in atTop, ∀ᶠ x : ℝ in atTop, ∃ W H : ℝ,
      let m := stride * d
      let η := 10 * (S + 1) / m
      ∀ {n : ℕ} {L δ p τ : ℝ} (P : Packing (Fin n) L L),
      L = x ^ 30 → 0 < δ → δ ≤ slopeCutoffAngle → 0 < p →
      p * x ^ 6 ≤ 2 * √(2 * a) → τ ∈ Ioc 0 (1 / (m * a)) →
      P.waste ≤ B * x ^ 18 → Ready P δ x p a S η τ radius err W H d k := by
  let V := 8 * √(2 * a)
  obtain ⟨k,size⟩ := grid_scale (V := V) (T := S + 1) (J := 2 * a * S * d)
    (by unfold V; positivity) (by positivity) fine pr pe
  refine ⟨k,?_⟩
  filter_upwards [transport_small pa ps nw pe pd,eventually_gt_atTop 0] with stride cost pk
  filter_upwards [size,cost (4 * ((k : ℝ) + 1)) (by positivity),
    eventually_ge_atTop 1,eventually_ge_atTop (4 * V)] with x fit bound hx large
  obtain ⟨W,H,grid,edgeCost⟩ := fit
  refine ⟨W,H,?_⟩
  intro m η n L δ p τ P eq hp hs pp tilt time mass
  subst L
  have px := zero_lt_one.trans_le hx
  have unit : (stride : ℝ) / m = 1 / d := by unfold m; push_cast; field_simp
  refine ⟨grid,?_,?_,?_,?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < x ^ 6)).mpr
    change V ≤ _
    linarith only [large.trans (le_self_pow₀ hx (by decide : 6 ≠ 0))]
  · unfold velocity
    rw [le_div_iff₀ (by positivity)]
    linarith only [tilt]
  · intro span N low count
    apply edgeCost span N low
    rw [← mul_div_assoc,mul_one] at count
    apply ((div_le_iff₀ (by positivity)).mp count).trans_eq
    field_simp
  intro clip cap N count
  refine bound P rfl hp hs pp tilt time cap mass _ ?_
  rw [Finset.card_range,unit]
  exact count

end CoverGrid

end SquarePacking.WastedSpace.SharpWaste.Gap
