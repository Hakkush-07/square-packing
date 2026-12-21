module

public import SquarePacking.Finite.SixDeletions.Assembly
public import SquarePacking.Finite.SixDeletions.Cap

/-! # Reduction to a single corner and one period of a straight wall

The local inputs concern one tile at a time. The extension theorem in
`SixDeletions.Extension` supplies the array comparison and the line at
height 5.8 from finite tests.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite.SixDeletions

/-- Reference measures in billionths. The corner precedes the corrections.
The wall includes the corrected lines in three periods and the area above 5.8. -/
structure References where
  corner : Measure Point
  wall : Measure Point

def WallPose (q : UnitSquare) : Prop :=
  q.closedTile ⊆ rect 15 15 ∧ q.center.1 ∈ Icc 7 8 ∧ q.center.2 ∈ Icc 0.5 6.8

/-- The two continuous domains of the corner and wall tests. -/
structure PoseChecks (R : References) : Prop where
  corner : ∀ q : UnitSquare, q.closedTile ⊆ rect 15 15 →
    q.center ∈ Icc 0.5 6.8 ×ˢ Icc 0.5 6.8 → (cornerTarget : ℝ) ≤ R.corner.real q.closedTile
  wall : ∀ q : UnitSquare, WallPose q → q.center.2 ≤ 6.5 →
    (∃ p ∈ q.closedTile, p.2 < 5.8 - 1 / 40) → (scale : ℝ) ≤ R.wall.real q.closedTile

/-- The shallow cap uses the area patch and the density on line 58. -/
structure LocalChecks (R : References) : Prop extends PoseChecks R where
  line58 : ∀ q : UnitSquare, WallPose q →
    scale * (1 - volume.real (cap q 5.8)) + capDensity * volume.real (chord q 5.8) ≤
      R.wall.real q.closedTile

theorem LocalChecks.wall_full {R : References} (h : LocalChecks R)
    {q : UnitSquare} (hq : WallPose q) : (scale : ℝ) ≤ R.wall.real q.closedTile := by
  by_cases hlow : ∃ p ∈ q.closedTile, p.2 < 5.8 - 1 / 40
  · apply h.wall q hq _ hlow
    obtain ⟨p, hp, hy⟩ := hlow
    linarith [(abs_lt.mp (offset_lt hp).2).1]
  push Not at hlow
  have hz : 5.8 ≤ q.center.2 := by
    have hp : (q.center.1, q.center.2 - 1 / 2) ∈ q.closedTile := by
      apply mem_of_sq_le
      norm_num
    linarith [show 5.8 - 1 / 40 ≤ q.center.2 - 1 / 2 from hlow _ hp]
  have ha := cap_area_le q hz (by norm_num : (0 : ℝ) ≤ 1 / 40) hlow
  have hm := h.line58 q hq
  norm_num [scale, capDensity] at hm ⊢
  linarith [show 0 ≤ volume.real (chord q 5.8) from measureReal_nonneg]

/-- Distance to the specified end of a coordinate interval. -/
def depth (a : ℝ) (far : Bool) (x : ℝ) : ℝ := if far then a - x else x

def Middle (a x : ℝ) : Prop := 6 < x ∧ x < a - 6

/-- The only array comparisons needed for the extension. In a corner the
opposite refit can only add mass, and only line 7 in either direction can
lose mass. A wall away from both ends dominates its periodic restriction. -/
structure Comparison {L : LineTotals} {a b : ℕ} (F : Lines L a b) (R : References) : Prop where
  corner : ∀ (q : UnitSquare) (i j : Bool), q.closedTile ⊆ rect a b →
    (∀ p ∈ q.closedTile, depth a i p.1 < 7.55 ∧ depth b j p.2 < 7.55) →
    ∃ r : UnitSquare, r.closedTile ⊆ rect 15 15 ∧
      r.center = (depth a i q.center.1, depth b j q.center.2) ∧
      R.corner.real r.closedTile ≤ F.base q.closedTile + 2 * reductions.sum
  horizontal : ∀ (q : UnitSquare) (j : Bool), q.closedTile ⊆ rect a b →
    (∀ p ∈ q.closedTile, Middle a p.1 ∧ depth b j p.2 < 7.55) →
    ∃ r : UnitSquare, r.closedTile ⊆ rect 15 15 ∧ r.center.1 ∈ Icc 7 8 ∧
      r.center.2 = depth b j q.center.2 ∧ R.wall.real r.closedTile ≤ F.base q.closedTile
  vertical : ∀ (q : UnitSquare) (i : Bool), q.closedTile ⊆ rect a b →
    (∀ p ∈ q.closedTile, depth a i p.1 < 7.55 ∧ Middle b p.2) →
    ∃ r : UnitSquare, r.closedTile ⊆ rect 15 15 ∧ r.center.1 ∈ Icc 7 8 ∧
      r.center.2 = depth a i q.center.1 ∧ R.wall.real r.closedTile ≤ F.base q.closedTile

private theorem classify {a x : ℝ} (hx : x ∈ Icc (1 / 2) (a - 1 / 2)) :
    (∃ i, depth a i x ∈ Icc 0.5 6.8 ∧
      ∀ z : ℝ, |z - x| < 709 / 1000 → depth a i z < 7.55) ∨
    (∀ z : ℝ, |z - x| < 709 / 1000 → Middle a z) := by
  by_cases h : x ≤ 6.8
  · exact Or.inl ⟨false, ⟨by simp [depth]; linarith [hx.1], h⟩,
      fun z hz => by simp [depth]; linarith [(abs_lt.mp hz).2]⟩
  by_cases h' : a - x ≤ 6.8
  · exact Or.inl ⟨true, ⟨by simp [depth]; linarith [hx.2], h'⟩,
      fun z hz => by simp [depth]; linarith [(abs_lt.mp hz).1]⟩
  exact Or.inr fun _ hz => ⟨by linarith [(abs_lt.mp hz).1], by linarith [(abs_lt.mp hz).2]⟩

private theorem in_band {a z : ℝ} {i : Bool} (hz : z ∈ Icc 0 a) (hd : depth a i z < 7.55) :
    z ∈ band a i := by
  cases i <;> simp [band, depth] at hd ⊢ <;> constructor <;> linarith [hz.1, hz.2]

theorem Comparison.covers {L : LineTotals} {a b : ℕ} {F : Lines L a b} {R : References}
    (c : Comparison F R) (h : LocalChecks R) (q : UnitSquare) (hq : q.closedTile ⊆ rect a b) :
    (scale : ℝ) ≤ F.charge q.closedTile := by
  obtain ⟨hx, hy⟩ := center_range hq
  rcases classify hx with ⟨i, hi, hxi⟩ | hxi <;>
    rcases classify hy with ⟨j, hj, hyj⟩ | hyj
  · have view (p) (hp : p ∈ q.closedTile) :=
      And.intro (hxi _ (offset_lt hp).1) (hyj _ (offset_lt hp).2)
    obtain ⟨r, hr, he, hm⟩ := c.corner q i j hq view
    have low := h.corner r hr (by rw [he]; exact ⟨hi, hj⟩)
    have sub : q.closedTile ⊆ block a b (i, j) := fun p hp =>
      ⟨in_band (hq hp).1 (view p hp).1, in_band (hq hp).2 (view p hp).2⟩
    apply le_trans _ (F.block_le sub)
    norm_num [scale, cornerTarget, supplement, refund] at hm low ⊢
    linarith
  · obtain ⟨r, hr, hx', he, hm⟩ := c.vertical q i hq fun _ hp =>
      ⟨hxi _ (offset_lt hp).1, hyj _ (offset_lt hp).2⟩
    exact (h.wall_full (q := r) ⟨hr, hx', he.symm ▸ hi⟩).trans (hm.trans (F.base_le _))
  · obtain ⟨r, hr, hx', he, hm⟩ := c.horizontal q j hq fun _ hp =>
      ⟨hxi _ (offset_lt hp).1, hyj _ (offset_lt hp).2⟩
    exact (h.wall_full (q := r) ⟨hr, hx', he.symm ▸ hj⟩).trans (hm.trans (F.base_le _))
  · apply F.patch_le
    intro p hp
    obtain ⟨hl, hr⟩ := hxi _ (offset_lt hp).1
    obtain ⟨hb, ht⟩ := hyj _ (offset_lt hp).2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The uniform construction is independent of the small boards and
the six-face certificate. See `Layout.uniform_of_check` for the reduction. -/
def Uniform : Prop :=
  ∃ (R : References) (L : LineTotals), LocalChecks R ∧
    ∀ a b : ℕ, 14 ≤ a → 14 ≤ b → ∃ F : Lines L a b, Comparison F R

/-- The covering measure in ordinary units, supported on the integer board. -/
theorem covering_measure (h : Uniform) {a b : ℕ} (ha : 14 ≤ a) (hb : 14 ≤ b) :
    ∃ μ : Measure Point, μ univ ≠ ⊤ ∧ μ (rect a b)ᶜ = 0 ∧
      μ.real univ = (a : ℝ) * b - 6.258339660 ∧
      ∀ q : UnitSquare, q.closedTile ⊆ rect a b → 1 ≤ μ.real q.closedTile := by
  obtain ⟨R, L, checks, boards⟩ := h
  obtain ⟨F, c⟩ := boards a b ha hb
  obtain ⟨ν, hf, hs, hm⟩ := F.exists_measure
  let k : ENNReal := ENNReal.ofReal (1 / scale)
  have hk : k.toReal = 1 / scale := ENNReal.toReal_ofReal (by positivity)
  refine ⟨k • ν, ?_, by simp [hs], ?_, ?_⟩
  · rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
  · rw [measureReal_ennreal_smul_apply, hk, hm univ MeasurableSet.univ, univ_inter,
      F.charge_rect ha hb]
    norm_num [scale]
    ring
  · intro q hq
    rw [measureReal_ennreal_smul_apply, hk, hm _ q.isClosed_closedTile.measurableSet,
      inter_eq_left.mpr hq]
    have hlow := c.covers checks q hq
    norm_num [scale] at hlow ⊢
    linarith

end SquarePacking.Finite.SixDeletions
