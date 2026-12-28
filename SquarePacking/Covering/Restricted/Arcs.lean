module

public import SquarePacking.Covering.Period

/-! # Short arcs from a single tilted test

The one-sided bound for the primitive controls an arc shorter than
the step minus the smoothing width. Leave some slack to include
atoms at both endpoints. For longer arcs an exact translation keeps the uniform mass term.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Covering.Restricted

variable {ν : Measure ℝ} [IsFiniteMeasure ν] {E s : ℝ}

theorem short_arc (test : TiltedTest ν E s) (he : 0 ≤ E) (hs : 0 < s) (cap : s ≤ 1 / 2)
    {u v : ℝ} (le : u ≤ v) (len : v - u ≤ s / 4) :
    ν.real (closedArc u v) ≤ 2 * ν.real univ * s + E / s := by
  have P := primitive_phase ν
  obtain ⟨b, hb, width, step⟩ := test.step he hs cap
  have fit : b ≤ s / 2 := by nlinarith
  have bound (w : ℝ) (hw : w ∈ Ico (u - s / 4) u) :
      primitive ν v - primitive ν w ≤ ν.real univ * (2 * s - (v - u)) + E / s := by
    let x := w - b
    have left : windowMean (primitive ν) b x ≤ primitive ν w + ν.real univ * b := by
      apply P.mean_le hb
      intro z hz
      have shift : w - z ≤ b := by unfold x at hz; linarith [hz.1]
      exact (P.drop z w (by unfold x at hz; linarith [hz.2])).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left shift P.mass) _)
    have right : primitive ν v - ν.real univ * (u + s - v) ≤
        windowMean (primitive ν) b (x + s) := by
      apply P.le_mean hb
      intro z hz
      unfold x at hz
      have shift : z - v ≤ u + s - v := by linarith [hz.2, hw.2]
      linarith only [P.drop v z (by linarith [hz.1, hw.1]), mul_le_mul_of_nonneg_left shift P.mass]
    linarith only [left, right, step x, mul_le_mul_of_nonneg_left (show b ≤ s by linarith) P.mass]
  refine (closedArc_of_local ν le (by positivity) bound).trans ?_
  linarith

/-- The displacement includes two spare widths. This permits taking the
left limit at the start of a closed arc while using a single window. -/
private theorem aligned {u v : ℝ} (hs : 0 < s) (cap : s ≤ 1 / 2)
    (he : 0 ≤ E) (steps : ∀ t : ℝ, 0 < t → t ≤ s → TiltedTest ν E t)
    (le : u < v) :
    ν.real (closedArc u v) ≤ (v - u) * ν.real univ +
      (3 * ν.real univ * s ^ 2 + 8 * E / (v - u) + 2 * (v - u) * E / s ^ 2) := by
  let d := v - u + 2 * s ^ 2
  have len := sub_pos.mpr le
  have dp : 0 < d := by unfold d; positivity
  let n := ⌈d / s⌉₊
  have lo : d ≤ n * s := (div_le_iff₀ hs).mp (Nat.le_ceil _)
  have np : (0 : ℝ) < n := pos_of_mul_pos_left (dp.trans_le lo) hs.le
  let t := d / n
  have tp : 0 < t := div_pos dp np
  have up : t ≤ s := (div_le_iff₀ np).mpr (by linarith)
  have price : n * (E / t) ≤ 8 * E / (v - u) + 2 * (v - u) * E / s ^ 2 := by
    have hi : (n : ℝ) < d / s + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ hs] at hi
    have bound : (n : ℝ) * s ≤ (v - u) + 2 * s := by unfold d at hi; nlinarith
    have sq : (n : ℝ) ^ 2 * s ^ 2 ≤ 8 * s ^ 2 + 2 * (v - u) ^ 2 := by
      nlinarith only [pow_le_pow_left₀ (by positivity) bound 2, sq_nonneg (v - u - 2 * s)]
    calc
      _ = (n : ℝ) ^ 2 * E / d := by unfold t; field_simp
      _ ≤ (n : ℝ) ^ 2 * E / (v - u) :=
        div_le_div_of_nonneg_left (by positivity) len (by unfold d; nlinarith)
      _ ≤ _ := by
        field_simp
        linarith only [mul_le_mul_of_nonneg_right sq he]
  have P := primitive_phase ν
  obtain ⟨b, hb, width, step⟩ := (steps t tp up).step he tp (up.trans cap)
  have wb : b ≤ s ^ 2 := width.trans (by gcongr)
  let x := u - 2 * s ^ 2
  apply closedArc_of_local ν le.le (sq_pos_of_pos hs)
  intro w hw
  have left : windowMean (primitive ν) b x ≤ primitive ν w + ν.real univ * (2 * s ^ 2) := by
    apply P.mean_le hb
    intro y hy
    unfold x at hy
    have hwy : w - y ≤ 2 * s ^ 2 := by linarith [hw.2, hy.1]
    exact (P.drop y w (by linarith [hw.1, hy.2])).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hwy P.mass) _)
  have right : primitive ν v - ν.real univ * s ^ 2 ≤ windowMean (primitive ν) b v := by
    apply P.le_mean hb
    intro y hy
    have dist : y - v ≤ s ^ 2 := by linarith [hy.2]
    linarith only [P.drop v y hy.1, mul_le_mul_of_nonneg_left dist P.mass]
  have jump := Phase.iterate step x n
  rw [show x + n * t = v by unfold x t; rw [mul_div_cancel₀ _ np.ne']; unfold d; ring] at jump
  linarith only [left, right, jump, price]

/-- s is the largest step used in the translation, h is the atom scale. -/
def Piece (A r h s : ℝ) (ν : Measure ℝ) : Prop :=
  IsFiniteMeasure ν ∧ 0 < r ∧ 0 < h ∧ h ≤ s ∧ s ≤ 1 / 2 ∧ ν.real univ ≤ A * r ∧
    ∀ t : ℝ, 0 < t → t ≤ s → TiltedTest ν (A * r * h ^ 2) t

def cost (α r h s : ℝ) := r * h + r * s ^ 2 + α * r * h ^ 2 / s ^ 2

theorem Piece.bound {A r h s u v : ℝ} {σ : Measure ℝ} (piece : Piece A r h s σ)
    (ha : 1 ≤ A) (le : u ≤ v) :
    σ.real (closedArc u v) - (v - u) * σ.real univ ≤ 32 * A * cost (v - u) r h s := by
  obtain ⟨fin, hr, hh, sm, cap, mass, test⟩ := piece
  have hs := hh.trans_le sm
  have len := sub_nonneg.mpr le
  have m : 0 ≤ σ.real univ := measureReal_nonneg
  have hn : 0 ≤ A * r * s ^ 2 := by positivity
  have nn : 0 ≤ A * ((v - u) * r * h ^ 2 / s ^ 2) := by positivity
  unfold cost
  by_cases tiny : v - u ≤ h / 4
  · have small := short_arc (test h hh sm) (by positivity) hh (sm.trans cap) le tiny
    rw [show A * r * h ^ 2 / h = A * r * h by field_simp] at small
    linarith only [small, hn, nn, mul_le_mul_of_nonneg_right mass hh.le, mul_nonneg len m,
      show 0 ≤ A * r * h by positivity]
  have pos : u < v := by linarith
  have large := aligned hs cap (by positivity) test pos
  have err : 8 * (A * r * h ^ 2) / (v - u) ≤ 32 * A * r * h := by
    rw [div_le_iff₀ (sub_pos.mpr pos)]
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge tiny) (by positivity : 0 ≤ A * r * h)]
  simp only [div_eq_mul_inv] at nn large err ⊢
  linarith only [large, hn, nn, err, mul_le_mul_of_nonneg_right mass (sq_nonneg s)]

end SquarePacking.Covering.Restricted
