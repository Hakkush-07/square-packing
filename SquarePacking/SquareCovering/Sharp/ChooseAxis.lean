module

public import SquarePacking.SquareCovering.Sharp.AxisChoice
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing one common scale for both physical directions -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste
open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

private theorem floor_budget {α J x θ β g : ℝ} (px : 0 < x) (pg : 0 < g)
    (limit : 2 * α + 2 * J + 4 * g ≤ θ * β) (P : WindowProfile) (pm : 0 < P.M)
    (mass : x ^ 8 ≤ 4 * P.M) (floor : P.floor = g * ((1 / x ^ 24) * x ^ 8)) :
    (2 * α + 2 * J) * (1 / x ^ 24) + P.floor / P.M ≤ θ * (β * (1 / x ^ 24)) := by
  rw [floor]
  have h : g * ((1 / x ^ 24) * x ^ 8) / P.M ≤ 4 * g * (1 / x ^ 24) := by
    rw [div_le_iff₀ pm]
    linarith only [mul_le_mul_of_nonneg_left mass (show 0 ≤ g * (1 / x ^ 24) by positivity)]
  linarith only [h, mul_le_mul_of_nonneg_right limit (show 0 ≤ 1 / x ^ 24 by positivity)]

theorem choose_axis {T β θ N γ ρ η κ τ f g δ₀ : ℝ} (pt : 0 < T)
    (pb : 0 < β) (pth : 0 < θ) (pn : 0 < N) (pg : 0 < γ) (sg : γ ≤ 1 / 10)
    (acc : Accuracy τ ρ η κ) (pk : 0 < κ) (pf : 0 < f) (pz : 0 < g)
    (slack : 4 * g < θ * β) (p0 : 0 < δ₀) :
    ∃ δ α B C R : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ δ ≤ ρ ∧ δ ≤ δ₀ ∧ 0 < α ∧ 3 * α ≤ 2 * β ∧
      0 < B ∧ 0 < C ∧ 0 < R ∧ ∀ᶠ x : ℝ in atTop, ∀ {n : ℕ}
      {t u : Fin n → UnitSquare} {L : ℝ}, u = reflect t → Covers t (rect L L) →
      0 ≤ L → n = number ⊤ L → ∀ test : ℝ → Prop, (∀ᵐ s : ℝ, test s) → ∀ side : Bool,
      ∃ (v : AxisProfiles t L δ .vertical) (h : AxisProfiles u L δ .horizontal),
        AxisChoice v h x B f α T N β θ C R test ∧
        (if side then v.Ready (x ^ 8) T (1 / x ^ 24) N γ ρ η κ
        else h.Ready (x ^ 8) T (1 / x ^ 24) N γ ρ η κ) := by
  obtain ⟨K, Ca, A, hk, hc, ha, pay⟩ := anchor_payment
  obtain ⟨B, b, grids⟩ := paired_grid
  obtain ⟨D, _, schedule⟩ := axis_schedule
  obtain ⟨C₀, J, _, _, select⟩ := select_short
  obtain ⟨R₀, _, mirror⟩ := reflected_anchors
  obtain ⟨y, py, tests⟩ := window_tests hk hc ha pg sg acc.split acc.trim pk pn pt pf pz
  let δ := min y (min ρ (min δ₀ (1 / 4)))
  have pd : 0 < δ := by have := acc.split; unfold δ; positivity
  obtain ⟨dy, dr, d0, hd⟩ : δ ≤ y ∧ δ ≤ ρ ∧ δ ≤ δ₀ ∧ δ ≤ 1 / 4 := by
    rw [← le_min_iff, ← le_min_iff, ← le_min_iff]
  have hs : δ ≤ Real.pi / 8 := by linarith [Real.pi_gt_three]
  obtain ⟨α, ⟨pa, sa, ba, scalar⟩, check⟩ :=
    ((launch_scale (N := N) pd pt pb pth slack B D J C₀ R₀).and (tests δ ⟨pd, dy⟩)).exists
  obtain ⟨C, R, pc, pr, account⟩ := short_account pa sa
  refine ⟨δ, α, B, C, R, pd, hd, dr, d0, pa, ba, b, pc, pr, ?_⟩
  filter_upwards [scalar, check] with x h bills
  intro n t u L eq c hl opt test passed side
  have c' : Covers u (rect L L) := eq.symm ▸ reflect_cover c
  have px : 0 < x := by linarith [h.large]
  have pe : 0 < 1 / x ^ 24 := by positivity
  obtain ⟨s, lt, pick, ev, eh, pass⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    ((isOpen_Iio.measure_pos volume (Set.nonempty_Iio : (Iio (-(x ^ 25 + 11))).Nonempty)).ne')
    (ae_restrict_of_ae ((grids eq c hl opt (by linarith [h.large] : 5 ≤ x) pd hs hd h.small).and
      ((exterior_phases c hl opt .vertical).and
        ((exterior_phases c' hl opt .horizontal).and passed))))
  change s < -(x ^ 25 + 11) at lt
  let r := L + (x ^ 25 + 11)
  have start : s ≤ -4 := by linarith [pow_pos px 25]
  have stop : L + 5 ≤ r := by unfold r; linarith [pow_pos px 25]
  have sr : s ≤ r := by linarith
  obtain ⟨_, ⟨F⟩, budget⟩ := (Classical.choose_spec transport).2 c hl opt pd hd
    (le_refl 0) (by positivity) .vertical (by linarith : s ≤ -1) sr
  obtain ⟨d, bud, cost⟩ := budget F
  obtain ⟨G, grid, paired, cover⟩ := pick lt.le r le_rfl F
  obtain ⟨Y, S, sch⟩ := schedule c hl pd hd (pow_pos px 8) pe pn h.schedule sr .vertical F
  obtain ⟨I, σ, sel, slopes, mt, size, keep⟩ :=
    select c hl opt pd hd sch start stop h.wide pe pn pt.le pa h.slow h.tilt h.shorter
  refine AxisChoice.build (I := I) (σ := σ) (g := g * ((1 / x ^ 24) * x ^ 8)) eq pd hs lt.le
    (le_refl r) grid cover paired pass side ?_ ?_
  · cases side
    · obtain ⟨Q, P, ready, prop, sh⟩ := launch_axis (σ := -σ) (pay c' hl opt pd hd pg sg acc)
        hl pd hs start stop (by filter_upwards [eh] with z hz; exact hz.1 (by linarith))
        paired px (reflect_schedule eq pd hs sch) sel.mem sel.duration
        (fun i j => sel.separate sch (by linarith) (by linarith) h.large pa h.grid
          (grid _ j.property) i) pg sg pf.le (show 0 ≤ g * ((1 / x ^ 24) * x ^ 8) by positivity)
        (mirror eq c hl opt pd hs hd pe pa h.wide h.room pt.le h.reflected sch sel)
        bills.1 bills.2
      have same : Exchange t u L δ (AxisProfiles.mk s r F G I σ Q P)
          (AxisProfiles.mk s r (reflectedFlow eq pd hs F) G I (-σ) Q P) := .mk eq pd hs
      exact ⟨Q, P, ready,
        (same.floors (W := x ^ 8) (f := f) (g := g * ((1 / x ^ 24) * x ^ 8))).mpr ⟨prop, sh⟩⟩
    · exact sel.launch c hl opt pd hs start stop
        (by filter_upwards [ev] with z hz; exact hz.1 (by linarith))
        grid h.large sch pt.le pa h.grid (pay c hl opt pd hd pg sg acc) pg sg pf.le
        (by positivity) bills.1 bills.2
  · intro Q P v floor μ data
    have ne : 0 ≤ (n - L ^ 2 : ℝ) := sub_nonneg.mpr (by simpa [sq] using c.area_le_card hl hl)
    exact account (E := transportFactor * (n - L ^ 2 : ℝ)) c hl opt pd hs sch sel data.life
      data.interior data.mass (fun i => floor_budget px pz h.floor (P i)
        (data.life i).weight.pos (data.mass i) (floor i)) data.short (by linarith)
      (by linarith) h.large h.grid pt.le (mul_nonneg (by norm_num) (gridLoss_nonneg px ne))
      h.fit h.band h.tiny grid cover bud cost slopes mt size (keep P data.life)

end SquarePacking.SquareCovering.Sharp
