module

public import SquarePacking.WastedSpace.BelowInteger.BandLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The rounded width permits many blocks with small accumulated tilt
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace SquarePacking.WastedSpace.BelowInteger

open Block

variable {ι : Type*} {l : Filter ι} {S t p g : ι → ℝ}

def panelRatio (S t : ℝ) := (1 / (S * t ^ 5)) ^ (1 / 4 : ℝ)

variable {L Δ : ι → ℝ}

namespace Optimal

variable (h : Optimal l L Δ t)
  (width : ∀ᶠ i in l, S i = bandWidth (L i) (Δ i) (t i ^ 4))
include h width

theorem ratio : Tendsto (fun i => S i / (L i * t i ^ 2)) l (𝓝 (1 / (6 * Real.sqrt 2))) := by
  apply h.width.congr'
  filter_upwards [width] with i e
  rw [e]

private theorem sizes' :
    ∀ᶠ i in l, 0 < S i ∧ 0 < t i ∧ 0 < panelRatio (S i) (t i) ∧
      S i * t i ^ 5 * panelRatio (S i) (t i) ^ 4 = 1 := by
  filter_upwards [h.sizes,h.positive,width] with i hs hw e
  have ps : 0 < S i := e.symm ▸ hw
  have pt := hs.2.2.2.1
  refine ⟨ps,pt,by unfold panelRatio; positivity,?_⟩
  unfold panelRatio
  rw [← Real.rpow_mul_natCast (by positivity),show (1 / 4 : ℝ) * ↑(4 : ℕ) = 1 by norm_num,
    Real.rpow_one,mul_one_div_cancel (by positivity)]

theorem scales : Scales l S t (fun i => panelRatio (S i) (t i)) := by
  have pos := h.sizes' width
  refine ⟨h.small,root_limit (n := 4) (by decide) (pos.mono fun _ e => e.2.2.1.le) ?_,
    root_limit (n := 4) (by decide) (pos.mono fun _ e =>
      (div_pos e.2.1 e.2.2.1).le) ?_,pos⟩
  · have u := h.gap.div ((h.ratio width).const_mul (12 * Real.sqrt 2)) (by positivity)
    rw [zero_div] at u
    apply u.congr'
    filter_upwards [h.sizes,pos] with i hs hi
    obtain ⟨hl,hd,_,ht,eq⟩ := hs
    obtain ⟨ps,_,_,e⟩ := hi
    simp only [Pi.div_apply,eq]
    field_simp
    linarith only [e]
  have u := (((h.ratio width).mul h.small).const_mul (12 * Real.sqrt 2))
  rw [mul_zero,mul_zero] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
  · exact Eventually.of_forall (fun i => by positivity)
  filter_upwards [h.sizes,pos] with i hs hi
  obtain ⟨hl,hd,du,ht,eq⟩ := hs
  obtain ⟨ps,_,pp,e⟩ := hi
  rw [eq]
  field_simp
  linarith only [e,du]

theorem space :
    ∀ᶠ i in l, 2 * layer (S i) (t i) (panelRatio (S i) (t i)) + S i * t i ^ 4 ≤
      L i - S i := by
  have s := h.scales width
  have u := ((h.ratio width).mul (h.small.pow 2)).mul
    ((((h.small.mul s.many).const_mul 2).add (h.small.pow 4)).add_const 1)
  norm_num at u
  filter_upwards [h.sizes,u.eventually_lt_const zero_lt_one] with i hs hi
  obtain ⟨hl,_,_,ht,_⟩ := hs
  unfold layer
  field_simp at hi
  linarith only [hi]

end Optimal

end SquarePacking.WastedSpace.BelowInteger
