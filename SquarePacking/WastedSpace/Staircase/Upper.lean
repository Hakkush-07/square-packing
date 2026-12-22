module

public import SquarePacking.WastedSpace.Staircase.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The sheared upper staircase

The step along a row has first tile coordinate exactly one. The second
coordinate is negative. The two axes together separate all pairs of rows.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.Staircase

namespace Frame

variable (f : Frame)

def start (i j : ℕ) := (i : ℝ) + f.p + j * f.d
def upperRow (i j : ℕ) : UnitSquare :=
  tileAt f.γ (f.start i j) (f.M + f.σ * f.start i j + i * f.pitch)
def uprightCol (i j : ℕ) : UnitSquare :=
  tileAt 0 i (f.M + f.σ * (i + 1) + (i + 1) * f.pitch + f.p + j)

theorem upper_coords {i j : ℕ} {z : Point} (hz : z ∈ (f.upperRow i j).openTile) :
    ∃ u v : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
      z.1 = f.start i j + u * f.c - v * f.p ∧
      z.2 = f.M + f.σ * f.start i j + i * f.pitch + u * f.p + v * f.c := by
  obtain ⟨u,v,hu,hU,hv,hV,hx,hy⟩ := inside_tile hz
  rw [show Real.cos f.γ = f.c from f.cos_eq] at hx hy
  exact ⟨u,v,hu,hU,hv,hV,hx,hy⟩

theorem upper_axes {i j : ℕ} {z : Point} (hz : z ∈ (f.upperRow i j).openTile) :
    ∃ u v : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
      f.c * z.1 + f.p * z.2 = f.p * f.M + (i + f.p) * (f.a - f.p * f.t) +
        j + i * f.pitch * f.p + u ∧
      -(f.p * z.1) + f.c * z.2 = f.c * f.M - f.t * f.c * f.start i j +
        i * f.pitch * f.c + v := by
  obtain ⟨u,v,hu,hU,hv,hV,hx,hy⟩ := f.upper_coords hz
  refine ⟨u,v,hu,hU,hv,hV,?_,?_⟩
  · rw [hx,hy]
    unfold σ start
    linear_combination (i + f.p + j * f.d) * f.slope + u * f.unit + j * f.step
  · rw [hx,hy]
    unfold σ
    linear_combination f.start i j * f.cs + v * f.unit

theorem upper_separate {i j k l : ℕ} (e : i < k) {z : Point}
    (h : z ∈ (f.upperRow i j).openTile) (g : z ∈ (f.upperRow k l).openTile) : False := by
  obtain ⟨u,v,_,hU,_,hV,hx,hy⟩ := f.upper_axes h
  obtain ⟨a,b,ha,_,hb,_,hx',hy'⟩ := f.upper_axes g
  let δ := ((k : ℝ) - i) * (f.a - f.p * f.t) + (l - (j : ℝ))
  have proj := row_separation f.t f.p f.ht (by linarith [f.small]) f.pnn
    (by linarith [f.psmall]) (k-i) (by omega) ((l : ℤ) - j)
  simp only [Nat.cast_sub e.le, Int.cast_sub, Int.cast_natCast] at proj
  change 1 ≤ δ + (k - (i : ℝ)) * f.pitch * f.p ∨
    1 ≤ (k - (i : ℝ)) * f.pitch * f.c - (f.t * f.c / (f.a - f.p * f.t)) * δ at proj
  rcases proj with h₁ | h₂
  · unfold δ at h₁
    linarith only [hx,hx',h₁,hU,ha]
  · have eq : f.start k l - f.start i j = f.d * δ := by
      unfold start δ
      linear_combination -((k : ℝ) - i) * f.step
    rw [show f.t * f.c / (f.a - f.p * f.t) = f.t * f.c * f.d by unfold d; ring] at h₂
    linarith only [hy,hy',h₂,hV,hb, congrArg (fun x => f.t * f.c * x) eq]

theorem upper_unique {i j k l : ℕ} {z : Point} (h : z ∈ (f.upperRow i j).openTile)
    (g : z ∈ (f.upperRow k l).openTile) : i = k ∧ j = l := by
  rcases lt_trichotomy i k with e | rfl | e
  · exact (f.upper_separate e h g).elim
  · obtain ⟨u,_,hu,hU,_,_,hx,_⟩ := f.upper_axes h
    obtain ⟨a,_,ha,hA,_,_,hx',_⟩ := f.upper_axes g
    exact ⟨rfl, index_eq hu hU ha hA (by linarith)⟩
  · exact (f.upper_separate e g h).elim

theorem upright_coords {i j : ℕ} {z : Point} (hz : z ∈ (f.uprightCol i j).openTile) :
    ∃ u v : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧ z.1 = i + u ∧
      z.2 = f.M + f.σ * (i + 1) + (i + 1) * f.pitch + f.p + j + v := by
  obtain ⟨u,v,hu,hU,hv,hV,hx,hy⟩ := inside_tile hz
  simp only [Real.sin_zero, Real.cos_zero, mul_one, mul_zero, add_zero, sub_zero] at hx hy
  exact ⟨u,v,hu,hU,hv,hV,hx,hy⟩

theorem upright_unique {i j k l : ℕ} {z : Point} (h : z ∈ (f.uprightCol i j).openTile)
    (g : z ∈ (f.uprightCol k l).openTile) : i = k ∧ j = l := by
  obtain ⟨u,v,hu,hU,hv,hV,hx,hy⟩ := f.upright_coords h
  obtain ⟨a,b,ha,hA,hb,hB,hx',hy'⟩ := f.upright_coords g
  have e := index_eq hu hU ha hA (hx.symm.trans hx')
  rw [e] at hy
  exact ⟨e, index_eq hv hV hb hB (by linarith)⟩

end Frame

namespace Block

variable {f : Frame} (b : Block f)

private theorem pitch_bound {i : ℕ} (hi : (i : ℝ) + 1 ≤ b.r) :
    (i + 1) * f.pitch - (i : ℝ) * f.t ≤ (i : ℝ) + 1 + 25 * f.t := by
  have h := mul_le_mul_of_nonneg_left f.pitch_hi (show 0 ≤ (i : ℝ) + 1 by positivity)
  linarith only [h, mul_le_mul_of_nonneg_right (hi.trans b.r_le) (sq_nonneg f.t), f.mt2]

private theorem above {z : Point} (h : f.M < f.Z z) (hx : z.1 ≤ f.m + 3) :
    0 < f.Y z := by
  rw [f.Z_eq] at h
  linarith [mul_le_mul_of_nonneg_left hx f.ht.le, f.mhi, f.psmall, f.small, f.Mlo, f.mlarge, f.pnn]

theorem upper_bounds {i j : ℕ} (h : Row b.r (f.m + 1) i j) {z : Point}
    (hz : z ∈ (f.upperRow i j).openTile) :
    z ∈ b.region ∧ f.M < f.Z z ∧ i < z.1 ∧ f.Z z < f.M + (i + 1) * f.pitch + f.t := by
  obtain ⟨u,v,hu,hU,hv,hV,hx,hy⟩ := f.upper_coords hz
  have inn := Nat.cast_nonneg (α := ℝ) i
  have il := h.bounds.1
  have jl := h.bounds.2
  rw [Nat.cast_add, Nat.cast_one] at jl
  have Z : f.Z z = f.M + i * f.pitch + u * f.t * f.c + v * (f.a - f.p * f.t) := by
    unfold Frame.Z
    rw [hx,hy]
    unfold Frame.σ
    linear_combination -u * f.cs + v * f.slope
  have low : f.M + i * f.pitch < f.Z z := by
    linarith only [Z, mul_pos (mul_pos hu f.ht) f.cpos, mul_pos hv (zero_lt_one.trans_le f.step_lo)]
  have high : f.Z z < f.M + (i + 1) * f.pitch + f.t := by
    have he : f.a - f.p * f.t ≤ f.pitch := by
      unfold Frame.pitch; nlinarith [mul_pos f.pp f.ht]
    have ec : u * f.c < 1 := (mul_le_of_le_one_right hu.le f.cle).trans_lt hU
    linarith only [Z, mul_lt_mul_of_pos_right ec f.ht, he,
      mul_lt_mul_of_pos_right hV (zero_lt_one.trans_le f.step_lo)]
  have lo : f.M < f.Z z := by linarith [mul_le_mul_of_nonneg_left f.pitch_lo inn]
  have left : (i : ℝ) < z.1 := by
    unfold Frame.start at hx
    linarith only [hx, mul_pos hu f.cpos, mul_lt_mul_of_pos_right hV f.pp,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) j) f.dp.le]
  have xp := inn.trans_lt left
  have xr : z.1 < i + f.p + ((f.m : ℝ) + 1 - i) * f.d := by
    have e := mul_le_mul_of_nonneg_right jl f.dp.le
    unfold Frame.start at hx
    linarith only [hx, e, mul_lt_mul_of_pos_right hU f.cpos, f.dc, mul_pos hv f.pp]
  have xr' : z.1 ≤ f.m + 3 := by
    linarith [mul_le_of_le_one_right
      (show 0 ≤ (f.m : ℝ) + 1 - i by linarith [b.r_le]) f.dle, f.psmall]
  have xd : f.X z < b.W := by
    have e := mul_le_mul_of_nonneg_left f.dub
      (show 0 ≤ (f.m : ℝ) + 1 - i by linarith [b.r_le])
    have e' : ((f.m : ℝ) + 1 - i) * (f.p * f.t) ≤ 2 * f.p := by
      have hh : ((f.m : ℝ) + 1 - i) * f.t ≤ 2 := by
        linarith [f.mhi, f.psmall, mul_nonneg inn f.ht.le, f.small]
      linarith [mul_le_mul_of_nonneg_left hh f.pnn]
    have zl : f.M + i < z.2 := by
      unfold Frame.Z at low
      linarith [mul_le_mul_of_nonneg_left f.pitch_lo inn, mul_pos f.σp xp]
    have ww := b.width.1
    unfold Frame.w at ww
    unfold Frame.X
    have id : (i : ℝ) * f.c = i - (i : ℝ) * f.t := by unfold Frame.c; ring
    linarith only [ww, xr, e, e', id, f.tM, f.cle, f.pnn, mul_lt_mul_of_pos_left zl f.ht]
  refine ⟨⟨xp, xd, above lo xr', ?_⟩, lo, left, high⟩
  rw [f.Z_eq] at high
  unfold Frame.H
  linarith only [high, il, b.pitch_bound il, mul_lt_mul_of_pos_left left f.ht, f.t_le, f.ht]

theorem upright_bounds {i j : ℕ} (h : Col b.r i j) {z : Point}
    (hz : z ∈ (f.uprightCol i j).openTile) :
    z ∈ b.region ∧ f.M < f.Z z ∧ z.1 < i + 1 ∧ f.M + (i + 1) * f.pitch + f.p < f.Z z := by
  obtain ⟨u,v,hu,hU,hv,hV,hx,hy⟩ := f.upright_coords hz
  have ij := h.bound
  have inn := Nat.cast_nonneg (α := ℝ) i
  have jnn := Nat.cast_nonneg (α := ℝ) j
  have xp : 0 < z.1 := by linarith
  have low : f.M + (i + 1) * f.pitch + f.p < f.Z z := by
    unfold Frame.Z
    linarith only [hy, jnn, hv, mul_lt_mul_of_pos_left (show z.1 < i + 1 by linarith) f.σp]
  have lo : f.M < f.Z z := by
    linarith [mul_le_mul_of_nonneg_left f.pitch_lo (show 0 ≤ (i : ℝ) + 1 by positivity), f.pp]
  refine ⟨⟨xp, ?_, above lo (by linarith [b.r_le]), ?_⟩, lo, by linarith, low⟩
  · have y : f.M < z.2 := by unfold Frame.Z at lo; linarith [mul_pos f.σp xp]
    unfold Frame.X
    linarith [f.wlo, b.width.1, b.r_le, f.tM, mul_lt_mul_of_pos_left y f.ht, f.pp]
  · have pitch := b.pitch_bound (show (i : ℝ) + 1 ≤ b.r by linarith)
    unfold Frame.Y Frame.H
    rw [hx, hy]
    unfold Frame.σ
    linarith only [pitch, ij, hV, mul_pos f.sp hu, f.shi, f.ht, f.t_le]

theorem upper : Fits f.angles {z | z ∈ b.region ∧ f.M < f.Z z}
    (b.r * ((f.m : ℝ) + 1)) := by
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add]
  apply Fits.layer b.r (f.m + 1) f.upperRow f.uprightCol
    (fun _ _ => by simp [Frame.upperRow, tileAt, Frame.angles])
    (fun _ _ => by simp [Frame.uprightCol, tileAt, Frame.angles])
  · intro i j h z hz
    exact ⟨(b.upper_bounds h hz).1, (b.upper_bounds h hz).2.1⟩
  · intro i j h z hz
    exact ⟨(b.upright_bounds h hz).1, (b.upright_bounds h hz).2.1⟩
  · exact fun _ _ _ _ _ _ _ => f.upper_unique
  · exact fun _ _ _ _ _ _ _ => f.upright_unique
  · intro i j k l h g z hi hk
    obtain ⟨_,_,xl,zt⟩ := b.upper_bounds h hi
    obtain ⟨_,_,xr,zb⟩ := b.upright_bounds g hk
    rcases le_or_gt i k with e | e
    · linarith only [zt, zb, f.t_le, f.ht, mul_le_mul_of_nonneg_right
        (show (i : ℝ) ≤ k by exact_mod_cast e) (zero_le_one.trans f.pitch_lo)]
    · linarith only [xl, xr, show (k : ℝ) + 1 ≤ i by exact_mod_cast e]

end Block

end SquarePacking.WastedSpace.Staircase
