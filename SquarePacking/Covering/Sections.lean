module

public import SquarePacking.Covering.Basic
public import SquarePacking.Covering.Tent
public import SquarePacking.Transport.SectionGeometry

/-! # Vertical sections of a unit square

A tilted chord, in projected coordinates, is an interval intersection. At
zero tilt the closed vertical edges need a separate count.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Covering

def cosine (θ : Real.Angle) := Real.cos (θ.toReal / 4)
def sine (θ : Real.Angle) := |Real.sin (θ.toReal / 4)|

theorem unit_circle (θ : Real.Angle) : cosine θ ^ 2 + sine θ ^ 2 = 1 := by
  rw [cosine, sine, sq_abs, Real.cos_sq_add_sin_sq]

theorem cosine_bounds (θ : Real.Angle) :
    1 / 2 ≤ cosine θ ∧ cosine θ ≤ 1 ∧ 1 ≤ cosine θ * (1 + cosine θ) := by
  have h := abs_le.mp θ.abs_toReal_le_pi
  have hc : 0 ≤ Real.cos (θ.toReal / 4) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hd : 0 ≤ Real.cos (2 * (θ.toReal / 4)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  rw [Real.cos_two_mul] at hd
  unfold cosine
  have half : 1 / 2 ≤ Real.cos (θ.toReal / 4) := by nlinarith
  exact ⟨half, Real.cos_le_one _, by nlinarith⟩

def slice (q : UnitSquare) (x : ℝ) : Set ℝ := {y | (x, y) ∈ q.closedTile}

def chord (q : UnitSquare) (x : ℝ) : ℝ := volume.real (slice q x)

private theorem affine_length {l h H d δ y₀ : ℝ} (hd : 0 < d) (hδ : δ = 1 ∨ δ = -1) :
    d * volume.real {y | H - d * (δ * (y - y₀)) ∈ Icc l h} = max (h - l) 0 := by
  rcases hδ with rfl | rfl
  · have e : {y | H - d * (1 * (y - y₀)) ∈ Icc l h} =
        Icc (y₀ + (H - h) / d) (y₀ + (H - l) / d) := by
      ext y
      simp only [mem_ofPred_eq, mem_Icc, one_mul, ← le_sub_iff_add_le',
        ← sub_le_iff_le_add', div_le_iff₀ hd, le_div_iff₀ hd]
      constructor <;> intro a <;> constructor <;> linarith
    rw [e, Real.volume_real_Icc, mul_max_of_nonneg _ _ hd.le, mul_zero]
    congr 1
    field_simp
    ring
  · have e : {y | H - d * (-1 * (y - y₀)) ∈ Icc l h} =
        Icc (y₀ + (l - H) / d) (y₀ + (h - H) / d) := by
      ext y
      simp only [mem_ofPred_eq, mem_Icc, neg_one_mul, ← le_sub_iff_add_le',
        ← sub_le_iff_le_add', div_le_iff₀ hd, le_div_iff₀ hd]
      constructor <;> intro a <;> constructor <;> linarith
    rw [e, Real.volume_real_Icc, mul_max_of_nonneg _ _ hd.le, mul_zero]
    congr 1
    field_simp
    ring

private theorem scaled {a : ℝ} (ha : 0 < a) (x : ℝ) :
    a * (1 / 2 - x) ∈ Icc 0 a ↔ x ∈ Icc (-(1 / 2)) (1 / 2) := by
  rw [mem_Icc, mem_Icc, mul_nonneg_iff_of_pos_left ha, mul_le_iff_le_one_right ha]
  constructor <;> intro h <;> constructor <;> linarith

private theorem projected {m c s : ℝ} (hm : 0 < m) (hc : 0 < c) (hs : 0 < s)
    (unit : c ^ 2 + s ^ 2 = 1) (X Y : ℝ) :
    let r := m * ((c + s) / 2 - X)
    let u := m * c * (1 / 2 - c * X) - m * c * s * Y
    u ∈ Icc (max 0 (r - m * s)) (min (m * c) r) ↔
      c * X + s * Y ∈ Icc (-(1 / 2)) (1 / 2) ∧
      s * X - c * Y ∈ Icc (-(1 / 2)) (1 / 2) := by
  intro r u
  have v : r - u = m * s * (1 / 2 - (s * X - c * Y)) := by
    unfold r u
    linear_combination m * X * unit
  have e : u = m * c * (1 / 2 - (c * X + s * Y)) := by unfold u; ring
  rw [← scaled (mul_pos hm hc), ← scaled (mul_pos hm hs), ← v, ← e]
  simp only [mem_Icc, max_le_iff, le_min_iff]
  grind

private theorem sign_choice {s t : ℝ} (hs : |t| = s) :
    ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧ t = δ * s := by
  rcases le_total 0 t with h | h
  · exact ⟨1, Or.inl rfl, by rw [← hs, abs_of_nonneg h, one_mul]⟩
  · exact ⟨-1, Or.inr rfl, by rw [← hs, abs_of_nonpos h, neg_one_mul, neg_neg]⟩

theorem chord_eq_tent {m c s : ℝ} (q : UnitSquare) (hm : 0 < m)
    (hc : 0 < c) (hs : 0 < s) (hcos : Real.cos q.angle = c)
    (hsin : |Real.sin q.angle| = s) (x : ℝ) :
    m * c * s * chord q x =
      tent (m * c) (m * s) (m * ((c + s) / 2 - (x - q.center.1))) := by
  have unit : c ^ 2 + s ^ 2 = 1 := by rw [← hcos, ← hsin, sq_abs, Real.cos_sq_add_sin_sq]
  obtain ⟨δ, hδ, sg⟩ := sign_choice hsin
  let r := m * ((c + s) / 2 - (x - q.center.1))
  let H := m * c * (1 / 2 - c * (x - q.center.1))
  have eq : slice q x = {y | H - m * c * s * (δ * (y - q.center.2)) ∈
      Icc (max 0 (r - m * s)) (min (m * c) r)} := by
    ext y
    change (x, y) ∈ q.closedTile ↔ _
    refine Iff.trans ?_ (projected hm hc hs unit (x - q.center.1) (δ * (y - q.center.2))).symm
    rcases hδ with rfl | rfl <;>
      simp only [UnitSquare.closedTile, mem_preimage, mem_prod, UnitSquare.coord,
        hcos, sg, mem_Icc] <;> constructor <;> intro a <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
        linarith
  rw [chord, eq, affine_length (by positivity) hδ]
  rfl

theorem horizontal_endpoints {L c s : ℝ} {q : UnitSquare}
    (fit : q.closedTile ⊆ board L) (hcos : Real.cos q.angle = c)
    (hsin : |Real.sin q.angle| = s) :
    0 < q.center.1 - (c + s) / 2 ∧ q.center.1 + (c + s) / 2 < L := by
  obtain ⟨δ, hδ, sg⟩ := sign_choice hsin
  have left := (fit (show q.verticalLine (-(1 / 2)) (δ / 2) ∈ q.closedTile by
    rw [UnitSquare.closedTile, mem_preimage, UnitSquare.coord_verticalLine, mem_prod]
    rcases hδ with rfl | rfl <;> norm_num)).1.1
  have right := (fit (show q.verticalLine (1 / 2) (-δ / 2) ∈ q.closedTile by
    rw [UnitSquare.closedTile, mem_preimage, UnitSquare.coord_verticalLine, mem_prod]
    rcases hδ with rfl | rfl <;> norm_num)).1.2
  rcases hδ with rfl | rfl <;> simp only [UnitSquare.verticalLine, hcos, sg] at left right <;>
    constructor <;> linarith

end SquarePacking.Covering
