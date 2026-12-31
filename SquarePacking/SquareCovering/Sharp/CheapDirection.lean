module

public import SquarePacking.SquareCovering.Sharp.ChooseAxis
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing the coordinate order after pricing the six variations -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste
open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ : ℝ}

structure Comparison (V : AxisProfiles t L δ .vertical) (H : AxisProfiles t L δ .horizontal)
    (x B f α T N β θ C R μ ε : ℝ) (ν : ↥V.I → Measure ℝ) : Prop where
  vert : V.Located x B f
  horiz : H.Located x B f
  v : V.SampleReady (x ^ 8) T (1 / x ^ 24) μ
  h : H.SampleReady (x ^ 8) T (1 / x ^ 24) μ
  account : AccountAt V x α T N β θ C R ν
  cheap : V.lowCost (x ^ 8) μ + H.highCost (x ^ 8) μ + V.returns T (1 / x ^ 24) ν ≤
    ENNReal.ofReal ((1 + 2 * ε) * (n - L ^ 2 : ℝ))

private theorem pick_half {a b c d e f : ℝ≥0∞} {ε E : ℝ} (p : 0 < ε) (h : 0 ≤ E)
    (sum : (a + b) + (c + d) + (e + f) ≤ ENNReal.ofReal ((2 + 3 * ε) * E)) :
    a + d + e ≤ ENNReal.ofReal ((1 + 2 * ε) * E) ∨
      b + c + f ≤ ENNReal.ofReal ((1 + 2 * ε) * E) := by
  by_contra! more
  have lt := ENNReal.add_lt_add more.1 more.2
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at lt
  exact lt.not_ge ((le_of_eq
    (by ac_rfl : a + d + e + (b + c + f) = a + b + (c + d) + (e + f))).trans
    (sum.trans (ENNReal.ofReal_le_ofReal (by nlinarith))))

theorem cheap_direction {T β θ f δ₀ ε : ℝ} (pt : 0 < T) (pb : 0 < β) (pth : 0 < θ)
    (pf : 0 < f) (p0 : 0 < δ₀) (pe : 0 < ε) (se : ε ≤ 1) :
    ∃ δ α B C R N : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ δ ≤ δ₀ ∧ 0 < α ∧ 3 * α ≤ 2 * β ∧
      0 < B ∧ 0 < C ∧ 0 < R ∧ 0 < N ∧ ∀ᶠ x : ℝ in atTop, ∀ {n : ℕ}
      {t : Fin n → UnitSquare} {L : ℝ}, Covers t (rect L L) → 0 ≤ L → n = number ⊤ L →
      ∀ (μ : ℝ) (test : (Fin n → UnitSquare) → ℝ → Prop),
      (∀ u, Covers u (rect L L) → ∀ᵐ s : ℝ, test u s) →
      ∃ (u : Fin n → UnitSquare) (V : AxisProfiles u L δ .vertical)
        (H : AxisProfiles u L δ .horizontal) (ν : ↥V.I → Measure ℝ),
        Covers u (rect L L) ∧ test u H.s ∧ Comparison V H x B f α T N β θ C R μ ε ν := by
  obtain ⟨τ, ρ, η, κ, acc, pk, six⟩ := six_costs pe
  let N := 50 * T * (diskArea 200).toReal / ε + 1
  have pn : 0 < N := by unfold N; positivity
  have big : 50 * T * (diskArea 200).toReal ≤ ε * N := by
    unfold N; rw [mul_add, mul_div_cancel₀ _ pe.ne']; linarith
  have pg : 0 < ε / 100 := by positivity
  have sg : ε / 100 ≤ 1 / 10 := by linarith
  have factor := sixFactor_le pe se pg le_rfl pn big
  obtain ⟨δ, α, B, C, R, pd, hd, dr, d0, pa, ba, b, pc, pr, choose⟩ :=
    choose_axis pt pb pth pn pg sg acc pk pf (show 0 < θ * β / 8 by positivity)
      (by nlinarith) p0
  have hs : δ ≤ Real.pi / 8 := by linarith [Real.pi_gt_three]
  refine ⟨δ, α, B, C, R, N, pd, hd, d0, pa, ba, b, pc, pr, pn, ?_⟩
  filter_upwards [choose, eventually_gt_atTop 0] with x pick px
  intro n t L c hl opt μ test ae
  have cr := reflect_cover c
  obtain ⟨V, H', v, rv⟩ := pick rfl c hl opt _ (ae _ cr) true
  obtain ⟨V', H, h, rh⟩ := pick (reflect_twice t).symm cr hl opt _ (ae _ c) false
  have ne : 0 ≤ (n - L ^ 2 : ℝ) := sub_nonneg.mpr (by simpa [sq] using c.area_le_card hl hl)
  obtain ⟨fv, fh, pay⟩ := six (V := V) (H := H) c hl opt pd dr (show 0 < 1 / x ^ 24 by positivity)
    pn pt.le rv rh
  have sv := AxisProfiles.Ready.sample (A := V) (μ := μ) rv fv pd hs
  have sh := AxisProfiles.Ready.sample (A := H) (μ := μ) rh fh pd hs
  have sv' := h.same.sample.mpr sh
  obtain ⟨ν, av⟩ := v.account μ sv
  obtain ⟨ν', ah⟩ := h.account μ sv'
  have lv := av.law
  have lh := ah.law
  rw [← mul_assoc] at lv lh
  obtain ⟨other, law, eq⟩ := h.same.measure lh
  have sum := (pay μ lv law).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right factor ne))
  rcases pick_half pe ne sum with cheap | cheap
  · exact ⟨t, V, H, ν, c, h.pass, v.vert, h.horiz, sv, sh, av, cheap⟩
  · refine ⟨reflect t, V', H', ν', cr, v.pass, h.vert, v.horiz, sv', v.same.sample.mp sv, ah, ?_⟩
    rw [(h.same.costs _ _).1, ← (v.same.costs _ _).2, eq]
    exact cheap

end SquarePacking.SquareCovering.Sharp
