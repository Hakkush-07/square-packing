module

public import SquarePacking.Deficiency.WallEndpoints.Potential
public import SquarePacking.Deficiency.WallEndpoints.Mask
public import SquarePacking.Deficiency.WallEndpoints.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Endpoint detection on both axes

Choose the accuracy and lower band before the flatness parameters.
One exceptional set per direction works for all flows, masks, shifts,
caps and penalty parameters at the given scale. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallEndpoints

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope PhysicalWindows

open Filter Spans

/-- W7 for the precise samples used in W13. The error in the lower
bound and the exceptional area fraction can be requested separately. -/
theorem w7 {w : ℝ → ℝ} {γ ε a τ : ℝ}
    (weight : Weight w γ ε) (pa : 0 < a) (pt : 0 < τ) (k : ℝ) :
    ∃ α₀ > (0 : ℝ), ∀ {α Y η : ℝ}, 0 < α → α ≤ α₀ → 10 ≤ Y → 0 < η →
      ∀ᶠ E : ℝ in atTop,
      let δ := E ^ (-1 / 12 : ℝ)
      let e := E ^ (-1 / 3 : ℝ)
      let W := E ^ (1 / 8 : ℝ)
      let U := E ^ (1 / 9 : ℝ)
      let β := E ^ (-1 / 8 : ℝ)
      ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L → P.waste ≤ E →
      ∀ d : TransportDirection, ∃ S : Set Point, MeasurableSet S ∧
        volume S ≤ ENNReal.ofReal (η * E ^ 2) ∧
        ∀ z ∈ rect L L, z ∉ S → transverseFlat P d Y e α z →
        let tile := P.pinwheelCompletion
        let g := magnitude tile δ d z
        g ∈ Icc (2 * a * e) (k * e) →
        (∀ {l r K J A ρ ξ D h : ℝ} {F : Flows tile δ l}
          {I J' : Finset ℤ} {V : ↥I → Tube tile δ} {H : ↥J' → Tube tile δ},
          Grid (F .vertical) r W U Y e α β K J A ρ ξ D h γ I V →
          Grid (F .horizontal) r W U Y e α β K J A ρ ξ D h γ J' H →
          Icc (z.2 - 10 * Y / e) (z.2 + 10 * Y / e) ⊆ Icc l r →
          free (Sum.elim V H) l r U d z) ∧
        ∀ {ξ M cap : ℝ}, 0 ≤ ξ → 0 < M → g ≤ cap →
          g - (2 * ξ + (k + 1) / M + τ) * e ≤
            PhysicalWindows.endpoint tile δ (fun x => w (x / U)) U (U - 12)
              (∫ x, w x) ξ (e * U) M cap d z := by
  have mass : 1 / 2 ≤ ∫ x, w x := by linarith [weight.mass, weight.narrow]
  obtain ⟨B, pb, kernel⟩ := rescale weight.smooth weight.range weight.support
    (by linarith : 0 < ∫ x, w x)
  have pc : 0 < 2 * fitCost B + 3 := by unfold fitCost; positivity
  refine ⟨min (min (1 / 4) (a / 2)) (τ / (2 * fitCost B + 3)), by positivity, ?_⟩
  intro α Y η pos le big tol
  rw [le_min_iff, le_min_iff] at le
  obtain ⟨⟨sa, lo⟩, st⟩ := le
  have acc := (le_div_iff₀' pc).mp st
  obtain ⟨C, cp, rows⟩ := direction_rows big pos sa
  filter_upwards [scales pos weight.positive tol k C] with E size
  intro δ e W U β n L P hl waste d
  obtain ⟨_, hp, hs, pe, se, pu, wide, pad, short, width, cut, tiny, speed, loss, cost⟩ := size
  have use := kernel (D := U - 12) pu (by linarith only [pad]) (by linarith only [pad])
  obtain ⟨S, ms, bnd, good⟩ := rows P hl pe se hp hs (by positivity) short d
  refine ⟨S, ms, bnd.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ cost)), ?_⟩
  · gcongr
  intro z hz out flat tile g band
  have low : 3 * α * e ≤ g := le_trans
    (mul_le_mul_of_nonneg_right (show 3 * α ≤ 2 * a by linarith) pe.le) band.1
  obtain ⟨fit, away⟩ := good z hz out flat cut tiny ⟨low, band.2⟩
  refine ⟨fun v u room => free_of_separated v u
    (width.trans (div_le_div_of_nonneg_right big pe.le)) (by linarith) pe room away, ?_⟩
  intro ξ M cap px pM top
  apply le_trans _ (endpoint_lower fit hl hp hs pu (by linarith only [wide])
    (by linarith) pb pe pos sa mass use speed loss band.2 px pM top)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (add_le_add le_rfl acc) pe.le) _

end SquarePacking.Deficiency.WallEndpoints
