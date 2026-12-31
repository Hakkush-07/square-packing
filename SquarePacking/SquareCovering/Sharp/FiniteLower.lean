module

public import SquarePacking.SquareCovering.Sharp.SelectColumn
public import SquarePacking.SquareCovering.Sharp.SampleError
public import SquarePacking.SquareCovering.Sharp.MomentPrice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The lower coefficient on a single optimal cover -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste
open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

variable {q s c u M T l w B f x X E L Δ A V₀ δ G C R N α B₀ m : ℝ}
    {t : Fin (number ⊤ L) → UnitSquare}
    {V : AxisProfiles t L δ .vertical} {H : AxisProfiles t L δ .horizontal}
    {ν : ↥V.I → Measure ℝ}

theorem finite_lower (h : Thresholds q s c u M T l w B f)
    (d : ComparisonScale x q s u M T l w δ A V₀ G C R N) (hl : 0 ≤ L)
    (pd : 0 < δ) (hd : δ ≤ 1 / 4) (dw : δ ≤ w)
    (sx : x ^ 36 ≤ X) (side : L = X * x ^ 48) (gap : X = Δ * x ^ 72)
    (ne : 0 ≤ E) (ce : E ≤ 20 * X) (eq : E = (number ⊤ L - L ^ 2 : ℝ))
    (P : Comparison V H x B₀ f α T N w w C R (M * (1 / x ^ 48)) q ν)
    (cov : Covers t (rect L L)) (pc : 0 < C) (pr : 0 < R) (pn : 0 < N)
    (pa : 0 < A) (pv : 0 < V₀) (sl : 3 * α ≤ 2 * w)
    (pass : SpanStart t L x δ α (w / 3) T m H.s)
    (col : ColumnTest L s c u w M t)
    (xx : x = inverseScale L) (xx' : X = SquareCovering.profile L) (dd : Δ = ⌈L⌉₊ - L)
    (test : PairLimit (fun z => ‖vector t L δ z‖)
      (fun z => ‖vector t L δ z‖ ∈ Icc (3 * (w / 3) * (1 / x ^ 24)) (T * (1 / x ^ 24)) ∧
        horizontalFlat (complete t L) m (1 / x ^ 24) (w / 3) z)
      (3 / (1 / x ^ 24) ^ 2) (ENNReal.ofReal (w * l / 20 * E / (1 / x ^ 24) ^ 2)))
    (straight : gridError V.F (x ^ 8) V.Q (fun _ y => y) ≤
      ENNReal.ofReal (straightFactor A V₀ * X ^ 2))
    (curved : gridError H.F (x ^ 8) H.Q H.F.position ≤ ENNReal.ofReal (w * (l * x ^ 48) * X))
    {g : Point → ℝ≥0∞} (mg : Measurable g) (ig : (∫⁻ z, g z) ≤ ENNReal.ofReal (B * X))
    (hor : Controlled (fun z => ‖vector t L δ z‖) g)
    (vert : Controlled ((fun z => ‖vector t L δ z‖) ∘ Prod.swap) (g ∘ Prod.swap))
    (cf : (∫⁻ r, lineFlux (TransportDirection.vertical.sectionVelocity (speed t L δ)) r) ≤
      ENNReal.ofReal (B * X)) :
    (coefficient - 62 * q) * X ≤ E := by
  have hx : 0 < x := by linarith [d.big]
  have px := (pow_pos hx 36).trans_le sx
  have pq := h.pos
  have pm : 0 < M := by linarith [h.cap]
  have pt := h.tilt
  have pl := h.step
  have pw := h.tol
  have pu := h.trim
  have sw : w ≤ 1 := by linarith [h.small, h.fine]
  let e := 1 / x ^ 24
  let p := l * x ^ 48
  let D := 1 / x ^ 48
  have pe : 0 < e := by unfold e; positivity
  have pp : 0 < p := by unfold p; positivity
  have pos : 0 < D := by unfold D; positivity
  have len : p * e ^ 2 = l := by unfold p e; field_simp
  obtain ⟨a, Y, Z, qa, ba, ny, nz, cheap, returns, low, high⟩ :=
      P.price cov hl (by linarith [d.big])
    px (eq ▸ ce) pq h.small h.fine h.floor h.tiny
  have ap := pq.trans_le qa
  have peak := (peakScale_spec ap ba).1
  obtain ⟨y, b, S, D₀, ends, env, bill, sample, flat, flat', inside⟩ :=
    select_column h d pd hd sx side gap ne ce eq P qa ba pa pv pass col xx xx' dd low straight
  have cap : p * ((a - q / 2) * D + q * D / 2) ≤ p * e ^ 2 * a := by
    unfold D e; exact le_of_eq (by ring)
  have limit : p * e ^ 2 * a ≤ 1 / 4 := by
    rw [len]
    exact (mul_le_mul_of_nonneg_left ba pl.le).trans h.short
  have step : p ≤ 1 / e ^ 2 :=
      (le_div_iff₀ (by positivity)).mpr (len.le.trans (by linarith [h.short]))
  obtain ⟨left, right⟩ := P.horiz.ends (by linarith [d.big])
  have account := P.account
  unfold AccountAt at account
  rw [← eq] at account
  obtain ⟨retain, price⟩ := two_spans sample account cov env (by linarith [d.col])
    (le_refl (M * D)) (pow_pos hx 8) P.h.grid left right cap limit pw.le
    (by linarith [d.ratio, h.fine, h.small]) (mul_pos peak pe) (mul_pos pw pe).le
    flat' (by exact le_of_eq (by unfold e; ring)) step test bill (d.room h.short sx ce)
    inside flat (by linarith only [mul_le_mul_of_nonneg_right sl pe.le])
    (mul_pos pt pe).le (by positivity) pw.le le_rfl mg ig hor vert cf
    (fun i => (P.h.finite i).2 _)
  have size := sample.line.size
  rw [one_pow, mul_one] at size
  have err := sample_error h d pd dw pc pr pn sx gap ne ce ap ba size
    (le_refl (ENNReal.ofReal (B * X))) (le_refl (ENNReal.ofReal (B * X))) le_rfl curved
  unfold AxisProfiles.returns at returns
  rw [mul_assoc] at returns
  rw [← returns] at price
  have upper := moment_price px pe pp ap ba ny nz h.remainder_nonneg pw d.ratio
    (high (ends false) (ends true)) err price
  have scale : Δ = D * e * X := by rw [gap]; unfold D e; field_simp
  rw [show (a - q / 2) * (1 / x ^ 48) + q * (1 / x ^ 48) / 2 = a * D by unfold D; ring] at retain
  rw [← eq] at cheap
  apply priced_bound (s := s) px pq h.small ce qa (add_nonneg ny nz) cheap (by linarith [h.energy])
    pw h.fine h.error
  exact clear_moment pe pp ap pos scale (by have := h.remainder_nonneg; positivity) retain upper

end SquarePacking.SquareCovering.Sharp
