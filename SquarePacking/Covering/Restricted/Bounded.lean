module

public import SquarePacking.Covering.Restricted.Bands
public import SquarePacking.Covering.Restricted.Arcs
public import SquarePacking.Covering.Certificate

/-! # The saving with a cutoff on the tilt

The parameter q is the reciprocal of the largest permitted sine.
There are two analytic inputs. The first uses arbitrary comparable
rectangles. The second needs only square boards, with the uniform
rectangle bound already available.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Covering.Restricted

/-- The cut and integrated tests for r = q²p⁹. -/
def Estimates (A : ℝ) : Prop :=
  ∀ (q a b c d D R : ℝ) (μ : Measure Point), IsFiniteMeasure μ → 2 ≤ q →
    ComparableSides (max (b - a) (d - c)) (b - a) (d - c) →
    TestsOn (box a b c d) (angles (1 / q)) μ → μ.real (box a b c d) ≤ (b - a) * (d - c) →
    1 ≤ D → InteriorBound a b c d D μ → 2 ≤ R →
    ∃ (n : ℕ) (p : ℕ → Fin 4 → ℝ) (ν : ℕ → Fin 4 → Measure ℝ),
      (∀ i < n, ∀ j, R * 2 ^ i ≤ p i j) ∧
      (∀ i < n, ∀ j, Band q A (q ^ 2 + D) (p i j) (ν i j)) ∧
      (b - a) * (d - c) - μ.real (box a b c d) ≤
        A * q ^ 2 * R ^ 9 + ∑ i ∈ Finset.range n, ∑ j, discrepancy (ν i j)

def uniform (A : ℝ) := 2 * A * (19616 * A ^ 2) ^ 9 + 2

variable {q A L U : ℝ}

theorem rectangle (ha : 1 ≤ A) (est : Estimates A) (hq : 2 ≤ q) (N : ℝ) :
    worst N (angles (1 / q)) ≤ uniform A * q ^ 2 := by
  let R := 19616 * A ^ 2
  have hr : 2 ≤ R := by unfold R; nlinarith
  have aux : worst N (angles (1 / q)) ≤ 2 * (A * q ^ 2 * R ^ 9 + q ^ 2 / 2) + 1 := by
    apply absorb (by positivity)
    intro a b c d D μ fin side cov light hd sub
    obtain ⟨n, p, ν, size, bands, cut⟩ := est q a b c d D R μ fin hq
      { side with width_le := le_max_left _ _, height_le := le_max_right _ _ }
      cov light hd sub hr
    have sum := sum_discrepancies (B := 1226 * A ^ 2 * (q ^ 2 + D)) hr (by positivity) n p ν size
      (fun i hi j => (bands i hi j).bound ha hq (by linarith))
    have half : 2 * ((4 : ℕ) : ℝ) * (1226 * A ^ 2 * (q ^ 2 + D)) / R = (q ^ 2 + D) / 2 := by
      unfold R
      push_cast
      field_simp
      ring
    rw [half] at sum
    linarith only [cut, sum]
  apply aux.trans
  unfold uniform R
  linarith only [show 1 ≤ q ^ 2 by nlinarith]

/-- For the two cuts at distance α below an integer, keep the deep
bands as discrepancies. For each of the shallower bands and the ends
retain the short-step estimates. The linear part of the arc masses
cancels against the excess area in the two cuts. -/
def ArcEstimates (U A : ℝ) : Prop :=
  ∀ (q L : ℝ) (μ : Measure Point), IsFiniteMeasure μ → 2 ≤ q → 0 < L →
    (∀ N, worst N (angles (1 / q)) ≤ U * q ^ 2) →
    Covers L (angles (1 / q)) μ → μ.real (board L) ≤ L ^ 2 →
    let α := (⌈L⌉₊ : ℝ) - L
    ∃ (n : ℕ) (p : ℕ → Fin 4 → ℝ) (ν : ℕ → Fin 4 → Measure ℝ)
        (m : ℕ) (r h s : Fin m → ℝ) (σ : Fin m → Measure ℝ),
      (∀ i < n, ∀ j, 2 * 2 ^ i ≤ p i j) ∧
      (∀ i < n, ∀ j, q ≤ p i j ^ 5 ∧ Band q A (A * q ^ 2) (p i j) (ν i j)) ∧
      (∀ j, Piece A (r j) (h j) (s j) (σ j)) ∧
      (∑ j, cost α (r j) (h j) (s j)) ≤ A * (q + α * q ^ 2) ∧
      L ^ 2 - μ.real (board L) ≤ A * (q + α * q ^ 2) +
        (∑ i ∈ Finset.range n, ∑ j, discrepancy (ν i j)) +
          ∑ j, ((σ j).real (closedArc (-α) 0) - α * (σ j).real univ)

def near (A : ℝ) := A + 4904 * A ^ 3 + 32 * A ^ 2

/-- The left-hand limit at each integer is controlled by arcs including the atom at zero. -/
theorem below (ha : 1 ≤ A) (est : ArcEstimates U A) (hq : 2 ≤ q)
    (rect : ∀ N, worst N (angles (1 / q)) ≤ U * q ^ 2) (hl : 0 < L) :
    saving L (angles (1 / q)) ≤ near A * (q + (⌈L⌉₊ - L) * q ^ 2) := by
  obtain ⟨μ, fin, cov, eq⟩ := (minimum_cover hl.le (angles (1 / q))).1
  have light : μ.real (board L) ≤ L ^ 2 := by
    rw [eq]
    exact sub_nonneg.mp (saving_nonneg hl.le _)
  let α := (⌈L⌉₊ : ℝ) - L
  have hn : 0 ≤ α := sub_nonneg.mpr (Nat.le_ceil L)
  obtain ⟨n, p, ν, m, r, h, s, σ, size, deep, pieces, scales, cut⟩ :=
    est q L μ fin hq hl rect cov light
  have large := sum_discrepancies (B := 1226 * A ^ 3 * q) le_rfl (by positivity) n p ν size
    (fun i hi j hp => by
      obtain ⟨depth, h⟩ := deep i hi j
      refine (h.deep ha hq (le_mul_of_one_le_left (by positivity) ha) hp depth).trans_eq ?_
      field_simp)
  push_cast at large
  have small : (∑ j, ((σ j).real (closedArc (-α) 0) - α * (σ j).real univ)) ≤
      32 * A ^ 2 * (q + α * q ^ 2) := by
    calc
      _ ≤ ∑ j, 32 * A * cost α (r j) (h j) (s j) := by
        apply Finset.sum_le_sum
        intro j _
        simpa using (pieces j).bound ha (show -α ≤ 0 by linarith)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left scales (by positivity : 0 ≤ 32 * A)).trans_eq (by
          unfold α
          ring)
  unfold saving near
  rw [← eq]
  unfold α at hn small
  linarith only [cut, large, small, show 0 ≤ A ^ 3 * ((⌈L⌉₊ : ℝ) - L) * q ^ 2 by positivity]

/-- The bound from below works relative to any larger integer. -/
theorem below_integer (ha : 1 ≤ A) (est : ArcEstimates U A) (hq : 2 ≤ q)
    (rect : ∀ N, worst N (angles (1 / q)) ≤ U * q ^ 2) (hl : 0 < L) {k : ℕ} (h : L ≤ k) :
    saving L (angles (1 / q)) ≤ near A * (q + (k - L) * q ^ 2) := by
  have ge : 0 ≤ near A := by unfold near; positivity
  have le : (⌈L⌉₊ : ℝ) ≤ k := by exact_mod_cast Nat.ceil_le.mpr h
  exact (below ha est hq rect hl).trans (by gcongr)

/-- Above an integer, restrict the cover to the smaller board. -/
theorem above_integer (ha : 1 ≤ A) (est : ArcEstimates U A) (hq : 2 ≤ q)
    (rect : ∀ N, worst N (angles (1 / q)) ≤ U * q ^ 2) (hl : 0 < L) {k : ℕ} (h : (k : ℝ) ≤ L) :
    saving L (angles (1 / q)) ≤ near A * (q + (L - k) * L) := by
  have ge : 2 ≤ near A := by
    unfold near
    nlinarith [show 0 ≤ A ^ 3 by positivity]
  obtain ⟨μ, fin, cov, eq⟩ := (minimum_cover hl.le (angles (1 / q))).1
  have sub : board k ⊆ board L := prod_mono (Ioo_subset_Ioo le_rfl h) (Ioo_subset_Ioo le_rfl h)
  have mono : budget k (angles (1 / q)) ≤ budget L (angles (1 / q)) := by
    rw [← eq]
    exact (budget_le (μ := μ) (fun t ht => cov t ⟨ht.1.trans sub, ht.2⟩)).trans
      (measureReal_mono sub)
  have side : saving k (angles (1 / q)) ≤ near A * q := by
    by_cases hk : k = 0
    · have nn := (minimum_cover (Nat.cast_nonneg (α := ℝ) k) (angles (1 / q))).1
      obtain ⟨σ, _, _, hσ⟩ := nn
      unfold saving
      rw [← hσ, hk, Nat.cast_zero, zero_pow (by decide)]
      exact (sub_nonpos.mpr measureReal_nonneg).trans (mul_nonneg (by linarith) (by linarith))
    simpa using below ha est hq rect (show (0 : ℝ) < k by positivity)
  unfold saving at side ⊢
  linarith only [side, mono, sq_nonneg (L - k),
    mul_le_mul_of_nonneg_right ge (mul_nonneg (sub_nonneg.mpr h) hl.le)]

/-- Simultaneous bounds for a common sine cutoff on all real boards. -/
theorem saving_le {C : ℝ} (hc : 1 ≤ C) (est : Estimates C)
    (ha : 1 ≤ A) (arcs : ArcEstimates (uniform C) A) (hq : 2 ≤ q) (hl : 0 < L) :
    saving L (angles (1 / q)) ≤ near A *
      (q + min ((⌈L⌉₊ - L) * q ^ 2) ((L - ⌊L⌋₊) * L)) := by
  have ge : 0 ≤ near A := by unfold near; positivity
  rw [← min_add_add_left, mul_min_of_nonneg _ _ ge]
  exact le_min (below ha arcs hq (rectangle hc est hq) hl)
    (above_integer ha arcs hq (rectangle hc est hq) hl (Nat.floor_le hl.le))

/-- At k = ⌊q/2⌋ the integer-side order q is already forced by vertical lines. -/
theorem sharp_integer (hq : 4 ≤ q) :
    q / 8 ≤ saving (⌊q / 2⌋₊ : ℝ) (angles (1 / q)) := by
  let k := ⌊q / 2⌋₊
  have qp : 0 < q := by linarith
  have hi : (k : ℝ) ≤ q / 2 := Nat.floor_le (by positivity)
  have lo : q / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have kp : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
  have cap : 1 / q < 1 := (div_lt_one qp).mpr (by linarith)
  refine le_trans ?_ (integer_lines kp (by positivity) cap (fun _ h => h))
  rw [le_div_iff₀ (sub_pos.mpr cap)]
  have half : 1 / 2 ≤ 1 - 1 / q * k := by field_simp; linarith
  have prod := mul_le_mul (show q / 4 ≤ k by linarith) half (by norm_num) (by positivity)
  linarith only [prod, show 0 ≤ q * (1 / q) by positivity]

end SquarePacking.Covering.Restricted
