module

public import SquarePacking.Finite.StrictCover
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp

/-! # Moving off the aligned orientations

Strict enlargement leaves enough room inside every enlarged tile for
a small rotation. Thus the integer boards only need checks at positive
reduced tilt, even when the original packing has edge contacts.
-/

@[expose] public section
noncomputable section

open Set Real

namespace SquarePacking.Finite.SevenDeletions

def Tilted (q : UnitSquare) : Prop := sin q.angle ≠ 0 ∧ cos q.angle ≠ 0

private theorem choose_angle (θ : ℝ) {s : ℝ} (hs : 1 < s) :
    ∃ a, (sin (θ + a) ≠ 0 ∧ cos (θ + a) ≠ 0) ∧ |cos a| + |sin a| < s := by
  by_cases ht : sin θ ≠ 0 ∧ cos θ ≠ 0
  · exact ⟨0, by simpa using ht, by simpa using hs⟩
  let a := min ((s - 1) / 2) (π / 4)
  have ha : 0 < a := lt_min (by linarith) (by linarith [pi_pos])
  have hp : a ≤ π / 4 := min_le_right ..
  have sn := (sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])).ne'
  have cs := (cos_pos_of_mem_Ioo (x := a) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).ne'
  refine ⟨a, ?_, ?_⟩
  · rw [sin_add, cos_add]
    have h := sin_sq_add_cos_sq θ
    by_cases hz : sin θ = 0
    · have hne : cos θ ≠ 0 := by intro he; simp [hz, he] at h
      simp [hz, sn, cs, hne]
    · have he : cos θ = 0 := by_contra fun hn => ht ⟨hz, hn⟩
      simp [he, sn, cs, hz]
  · have h : |sin a| ≤ a := abs_sin_le_abs.trans_eq (abs_of_pos ha)
    have hl : a ≤ (s - 1) / 2 := min_le_left ..
    linarith [abs_cos_le_one a]

private def turn (q : UnitSquare) (s a : ℝ) : UnitSquare :=
  ⟨(s * q.center.1, s * q.center.2), q.angle + a⟩

private theorem pull_turn (q : UnitSquare) {s a : ℝ} (hs : 1 < s)
    (ha : |cos a| + |sin a| < s) {p : Point} (hp : p ∈ (turn q s a).closedTile) :
    (p.1 / s, p.2 / s) ∈ q.openTile := by
  have hs₀ : 0 < s := by linarith
  let z := (turn q s a).coord p
  have e : q.coord (p.1 / s, p.2 / s) =
      ((z.1 * cos a - z.2 * sin a) / s, (z.2 * cos a + z.1 * sin a) / s) := by
    have eq := (turn q s a).verticalLine_coord p
    change (turn q s a).verticalLine z.1 z.2 = p at eq
    have hx := congrArg Prod.fst eq
    have hy := congrArg Prod.snd eq
    simp only [UnitSquare.verticalLine, turn] at hx hy
    have hc : cos (q.angle + a) * cos q.angle + sin (q.angle + a) * sin q.angle = cos a := by
      rw [← cos_sub, add_sub_cancel_left]
    have hn : sin (q.angle + a) * cos q.angle - cos (q.angle + a) * sin q.angle = sin a := by
      rw [← sin_sub, add_sub_cancel_left]
    ext <;> simp only [UnitSquare.coord, ← hx, ← hy] <;> field_simp
    · linear_combination z.1 * hc - z.2 * hn
    · linear_combination z.2 * hc + z.1 * hn
  have limit {u v : ℝ} (hu : |u| ≤ 1 / 2) (hv : |v| ≤ 1 / 2) :
      (u * cos a + v * sin a) / s ∈ Ioo (-(1 / 2)) (1 / 2) := by
    apply abs_lt.mp
    rw [abs_div, abs_of_pos hs₀, div_lt_iff₀ hs₀]
    refine (abs_add_le ..).trans_lt ?_
    rw [abs_mul, abs_mul]
    linarith [mul_le_mul_of_nonneg_right hu (abs_nonneg (cos a)),
      mul_le_mul_of_nonneg_right hv (abs_nonneg (sin a))]
  have hx : |z.1| ≤ 1 / 2 := abs_le.mpr hp.1
  have hy : |z.2| ≤ 1 / 2 := abs_le.mpr hp.2
  rw [UnitSquare.openTile, mem_preimage, e, sub_eq_add_neg, ← neg_mul]
  exact ⟨limit hx (by rwa [abs_neg]), limit hy hx⟩

theorem exists_tilted {n : ℕ} {x b : ℝ} (P : Packing (Fin n) x x)
    (hx : 0 ≤ x) (hb : x < b) :
    ∃ tile : Fin n → UnitSquare, (∀ i, (tile i).closedTile ⊆ rect b b) ∧
      (∀ i, Tilted (tile i)) ∧
      Pairwise fun i j => Disjoint (tile i).closedTile (tile j).closedTile := by
  let s := (b + 1) / (x + 1)
  have hs : 1 < s := (one_lt_div (by linarith : 0 < x + 1)).mpr (by linarith)
  have hs₀ : 0 < s := by linarith
  choose a h using fun i => choose_angle (P.tile i).angle hs
  have grow {z : ℝ} (hz : z / s ∈ Ioo 0 x) : z ∈ Icc 0 b := by
    have he : s * (x + 1) = b + 1 := div_mul_cancel₀ _ (by linarith)
    exact ⟨by linarith [(lt_div_iff₀ hs₀).mp hz.1],
      by linarith [(div_lt_iff₀ hs₀).mp hz.2]⟩
  have pull (i) {p : Point} := pull_turn (P.tile i) hs (h i).2 (p := p)
  refine ⟨fun i => turn (P.tile i) s (a i), ?_, fun i => (h i).1, ?_⟩
  · intro i p hp
    have hmem := P.openTile_subset i (pull i hp)
    exact ⟨grow hmem.1, grow hmem.2⟩
  · intro i j hij
    exact disjoint_left.mpr fun _ hi hj =>
      disjoint_left.mp (P.disjoint hij) (pull i hi) (pull j hj)

end SquarePacking.Finite.SevenDeletions
