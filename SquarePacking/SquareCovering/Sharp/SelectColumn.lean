module

public import SquarePacking.SquareCovering.Sharp.CoverScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One sample for the two comparisons and the retained energy -/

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

theorem select_column {a : ℝ} (h : Thresholds q s c u M T l w B f)
    (d : ComparisonScale x q s u M T l w δ A V₀ G C R N)
    (pd : 0 < δ) (hd : δ ≤ 1 / 4)
    (sx : x ^ 36 ≤ X) (side : L = X * x ^ 48) (gap : X = Δ * x ^ 72)
    (ne : 0 ≤ E) (ce : E ≤ 20 * X) (eq : E = (number ⊤ L - L ^ 2 : ℝ))
    (P : Comparison V H x B₀ f α T N w w C R (M * (1 / x ^ 48)) q ν)
    (qa : q ≤ a) (ba : a ≤ 100) (pa : 0 < A) (pv : 0 < V₀)
    (pass : SpanStart t L x δ α (w / 3) T m H.s)
    (col : ColumnTest L s c u w M t)
    (xx : x = inverseScale L) (xx' : X = SquareCovering.profile L) (dd : Δ = ⌈L⌉₊ - L)
    (low : (∑ i, x ^ 8 * (V.Q i).price V.F (edge (x ^ 8) i) (M * (1 / x ^ 48))) ≤
      (a - 3 * q / 4) * X)
    (straight : gridError V.F (x ^ 8) V.Q (fun _ y => y) ≤
      ENNReal.ofReal (straightFactor A V₀ * X ^ 2)) :
    let p := l * x ^ 48
    let e := 1 / x ^ 24
    let D := 1 / x ^ 48
    ∃ (y : ℝ) (g : ℝ → ℝ) (S : Set ℝ) (D₀ : ℝ → ℝ) (ends : Bool → ℝ),
      (∀ z, envelope t (y, z) ≤ M * D) ∧ (∫ z, D₀ z) ≤ transportFactor * E ∧
      SpanSample H.F H.r D₀ ends H.G y p (1 / x ^ 17) (T * e) (x ^ 8) (2 * x ^ 25) S g
        (X * x ^ 23) Δ (M * D) (u * D) ((a - q / 2) * D) (q * D) (s * Δ) w ∧
      FlatOn H.F y p S 10 e α ∧ FlatOn H.F y p S m e (w / 3) ∧
      ∀ z ∈ S, ∀ b, |b - z| = p ∨ b = z → ∀ r ∈ Icc (-10) (L + 10), move H.F y r b ∈ Icc 0 L := by
  intro p e D
  have hx : 0 < x := by linarith [d.big]
  have ox : 1 ≤ x := by linarith [d.big]
  have px := (pow_pos hx 36).trans_le sx
  have pq := h.pos
  have pm : 0 < M := by linarith [h.cap]
  have pl := h.step
  have pw := h.tol
  have pu := h.trim
  have pt := h.tilt
  have pp : 0 < p := by unfold p; positivity
  have pe : 0 < e := by unfold e; positivity
  have pos : 0 < D := by unfold D; positivity
  have sw : w ≤ 1 := by linarith [h.small, h.fine]
  have wide : p ≤ x ^ 48 := mul_le_of_le_one_left (by positivity) (by linarith [h.short])
  have room : p + 2 * (transportFactor * E) < X * x ^ 23 := d.room h.short sx ce
  have ht := transportFactor_pos
  have reach : p ≤ X * x ^ 23 := by linarith only [room, mul_nonneg ht.le ne]
  have nz : 0 ≤ widthLoss x E := mul_nonneg (by norm_num) (gridLoss_nonneg hx ne)
  have fee : 0 ≤ straightFactor A V₀ * X ^ 2 := by unfold straightFactor; positivity
  have cp := P.vert.cover
  have ch := P.horiz.cover
  rw [← eq] at cp ch
  obtain ⟨vs, vr⟩ := P.vert.ends (by linarith [d.big])
  have width := column_width_room h ox sx ce side gap qa ba d.width d.grid
  unfold ColumnTest at col
  rw [← xx, ← xx', ← dd, ← eq] at col
  obtain ⟨y, hy, _, env, g, choose⟩ := col (h := p) (J := X * x ^ 23) (X := 0)
    (A := (a - q / 2) * D) (κ := q * D) pd hd d.col d.trim
    (by rw [abs_of_pos pp, one_div_one_div]; exact wide) (by rwa [abs_of_pos pp])
    (by linarith : V.s ≤ -4) (by linarith : L + 5 ≤ V.r) cp P.v.grid (pow_pos hx 8)
    (mul_pos (by linarith) pos) (mul_lt_mul_of_pos_right (by linarith [h.cap]) pos)
    (mul_pos pq pos) le_rfl nz (mul_nonneg (by linarith) px.le) fee
    (fun i => (P.v.finite i).1) low straight width ∅ (by simp)
  let Z := widthLoss x E
  have row := column_height h ox sx ce gap d.rows
  have ny : 0 ≤ launchLoss x (transportFactor * E) Z (T * e) := by
    have : 0 ≤ Z := nz
    unfold launchLoss rowLoss
    positivity
  unfold SpanStart at pass
  rw [← eq] at pass
  obtain ⟨D₀, ends, bill, start⟩ := pass P.horiz.start H.r P.horiz.stop H.F
  obtain ⟨S, sample, rest⟩ := start hy ch nz (mul_pos pu pos) (by linarith [d.cap])
    (d.step.trans (mul_le_of_le_one_left pp.le sw)) wide room (choose ny row)
  exact ⟨y, g, S, D₀, ends, env, bill, sample, rest⟩

end SquarePacking.SquareCovering.Sharp
