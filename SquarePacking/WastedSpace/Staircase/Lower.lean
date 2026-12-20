module

public import SquarePacking.WastedSpace.Staircase.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The lower staircase layer

Rows of tilt γ interleave with columns of tilt β. A row and a column
separate in Y or in X according to their indices.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.Staircase

namespace Frame

variable (f : Frame)

def lowerRow (i j : ℕ) : UnitSquare :=
  tileAt f.γ (f.p + j * f.c) (f.s * f.p + i * f.a + j * f.p)

theorem lower_coords {i j : ℕ} {z : Point} (hz : z ∈ (f.lowerRow i j).openTile) :
    ∃ u v : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
      z.1 = f.p + (j + u) * f.c - v * f.p ∧ f.Y z = (i + v) * f.a := by
  obtain ⟨u,v,hu,hU,hv,hV,hx,hy⟩ := inside_tile hz
  change z.1 = _ + u * Real.cos f.γ - v * f.p at hx
  change z.2 = _ + u * f.p + v * Real.cos f.γ at hy
  rw [show Real.cos f.γ = f.c from f.cos_eq] at hx hy
  refine ⟨u,v,hu,hU,hv,hV, by linarith, ?_⟩
  unfold Y
  rw [hx, hy]
  linear_combination -(j + u) * f.cs + v * f.slope

theorem lower_unique {i j k l : ℕ} {z : Point} (h : z ∈ (f.lowerRow i j).openTile)
    (h' : z ∈ (f.lowerRow k l).openTile) : i = k ∧ j = l := by
  obtain ⟨u,v,hu,hU,hv,hV,hx,hy⟩ := f.lower_coords h
  obtain ⟨a,b,ha,hA,hb,hB,hx',hy'⟩ := f.lower_coords h'
  have e := mul_right_cancel₀ f.ap.ne' (hy.symm.trans hy')
  have eq := index_eq hv hV hb hB e
  have ev : v = b := by rw [eq] at e; linarith
  rw [ev] at hx
  exact ⟨eq, index_eq hu hU ha hA (mul_right_cancel₀ f.cpos.ne' (by linarith))⟩

theorem lower_bounds {i j : ℕ} (h : Row f.m f.m i j) {z : Point}
    (hz : z ∈ (f.lowerRow i j).openTile) :
    0 < z.1 ∧ i * f.a < f.Y z ∧ f.Y z < (i + 1) * f.a ∧
      f.X z < f.c * f.m + f.p - i ∧ f.Z z < f.M := by
  obtain ⟨u,v,hu,hU,hv,hV,hx,hy⟩ := f.lower_coords hz
  have xp : 0 < z.1 := by
    linarith only [hx, mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) hu) f.cpos,
      mul_lt_mul_of_pos_right hV f.pp]
  have bot : i * f.a < f.Y z := by linarith [mul_pos hv f.ap]
  have top : f.Y z < (i + 1) * f.a := by linarith [mul_lt_mul_of_pos_right hV f.ap]
  have xr : z.1 < f.p + ((f.m : ℝ) - i) * f.c := by
    have hji : (j : ℝ) + u < (f.m : ℝ) - i := by linarith [h.bounds.2]
    linarith [mul_lt_mul_of_pos_right hji f.cpos, mul_pos hv f.pp]
  refine ⟨xp, bot, top, ?_, ?_⟩
  · have lower : (i : ℝ) < z.2 := by
      unfold Y at bot
      linarith [mul_pos f.sp xp, mul_le_mul_of_nonneg_left f.alo (Nat.cast_nonneg i),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) i) f.ht.le]
    unfold X
    unfold c at xr ⊢
    linarith [mul_lt_mul_of_pos_left lower f.ht]
  · have xs : z.1 < f.p + (f.m : ℝ) - i := by
      linarith [mul_le_of_le_one_right
        (show 0 ≤ (f.m : ℝ) - i by linarith [h.bounds.1]) f.cle]
    have ia := mul_le_mul_of_nonneg_left f.alo
      (show 0 ≤ (f.m : ℝ) - i - 1 by linarith [h.bounds.1])
    rw [f.Z_eq]; unfold M
    linarith only [top, mul_lt_mul_of_pos_left xs f.ht, ia, h.bounds.1,
      mul_le_mul_of_nonneg_left f.psmall f.ht.le, f.t_le, f.ht]

end Frame

namespace Block

variable {f : Frame} (b : Block f)

/-- Intersection of X = W − iD with Y = (i+1)a. -/
def cornerX (i : ℕ) := (b.W - i * f.D + f.t * ((i + 1) * f.a)) / (1 - f.t * f.s)
def cornerY (i : ℕ) := (i + 1) * f.a + f.s * b.cornerX i

def lowerCol (i j : ℕ) : UnitSquare :=
  tileAt f.β (b.cornerX i - f.C + j * f.t * f.C)
    (b.cornerY i + f.t * f.C + j * f.C)

theorem corner (i : ℕ) : b.cornerX i - f.t * b.cornerY i = b.W - i * f.D := by
  have hs : f.s ≤ 1 := by linarith [f.shi, f.psmall]
  have pos : 0 < 1 - f.t * f.s := by
    linarith [mul_le_of_le_one_right f.ht.le hs, f.small]
  have h : b.cornerX i * (1 - f.t * f.s) = _ := div_mul_cancel₀
    (b.W - i * f.D + f.t * ((i + 1) * f.a)) pos.ne'
  unfold cornerY; linarith

theorem column_coords {i j : ℕ} {z : Point} (hz : z ∈ (b.lowerCol i j).openTile) :
    ∃ u v : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
      f.X z = b.W - (i + u) * f.D ∧
      f.Y z = (i + 1) * f.a + u * f.C * (f.s + f.t) +
        (j + v) * f.C * (1 - f.t * f.s) ∧
      z.2 + f.t * z.1 = b.cornerY i + f.t * b.cornerX i + (j + v) * f.D := by
  obtain ⟨u,v,hu,hU,hv,hV,hx,hy⟩ := inside_tile hz
  rw [f.sin_eq, show Real.cos f.β = f.C from rfl] at hx hy
  refine ⟨1-u,v,by linarith,by linarith,hv,hV,?_,?_,?_⟩
  · unfold Frame.X
    rw [hx, hy]
    linear_combination b.corner i + (1-u) * f.Dformula
  · unfold Frame.Y
    rw [hx, hy]
    unfold cornerY
    ring
  · rw [hx, hy, f.Dformula]; ring

theorem column_unique {i j k l : ℕ} {z : Point} (h : z ∈ (b.lowerCol i j).openTile)
    (h' : z ∈ (b.lowerCol k l).openTile) : i = k ∧ j = l := by
  obtain ⟨u,v,hu,hU,hv,hV,hx,_,hy⟩ := b.column_coords h
  obtain ⟨a,c,ha,hA,hc,hC,hx',_,hy'⟩ := b.column_coords h'
  have pos := zero_lt_one.trans_le f.Dlo
  have eq := index_eq hu hU ha hA (i := i) (j := k)
    (mul_right_cancel₀ pos.ne' (by linarith))
  rw [eq] at hy
  exact ⟨eq, index_eq hv hV hc hC (mul_right_cancel₀ pos.ne' (by linarith))⟩

theorem column_bounds {i j : ℕ} (h : Col f.m i j) {z : Point}
    (hz : z ∈ (b.lowerCol i j).openTile) :
    z ∈ b.region ∧ f.c * f.m + f.p - i - 1 < f.X z ∧
      (i + 1) * f.a < f.Y z ∧ f.Z z < f.M := by
  obtain ⟨u,v,hu,hU,hv,hV,hx,hy,_⟩ := b.column_coords hz
  have ij := h.bound
  have inn : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have jnn : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have up : 0 < (i : ℝ) + u := by linarith
  have vp : 0 < (j : ℝ) + v := by linarith
  have xhi : f.X z < b.W - i := by
    linarith [mul_le_mul_of_nonneg_left f.Dlo up.le]
  have xb : f.c * f.m + f.p - i - 1 < f.X z := by
    have hi := b.width.1
    unfold Frame.w at hi
    linarith only [hx, hi, mul_le_mul_of_nonneg_left f.Dhi up.le,
      mul_le_mul_of_nonneg_right (show (i : ℝ) + u ≤ f.m by linarith) (sq_nonneg f.t),
      f.mt2, f.t_le, f.ht, hU]
  have x0 : 0 < f.X z := by linarith [f.cm, f.mhi, f.t_le, f.ht]
  have st : 0 < 1 - f.t * f.s := by
    have hs : f.s ≤ 1 := by linarith [f.shi, f.psmall]
    linarith [mul_le_of_le_one_right f.ht.le hs, f.small]
  have ylo : (i + 1) * f.a < f.Y z := by
    linarith only [hy, mul_pos (mul_pos hu f.Cp) (add_pos f.sp f.ht),
      mul_pos (mul_pos vp f.Cp) st]
  have y0 : 0 < f.Y z := (mul_pos (by linarith) f.ap).trans ylo
  have xp : 0 < z.1 := by
    apply pos_of_mul_pos_right _ st.le
    unfold Frame.X at x0
    unfold Frame.Y at y0
    linarith only [x0, mul_pos f.ht y0]
  have yh : f.Y z < (i + 1) * f.a + (f.s + f.t) + (j + 1) := by
    have q : u * f.C ≤ 1 := (mul_le_of_le_one_right hu.le f.Cle).trans hU.le
    have r : (j + v) * f.C * (1 - f.t * f.s) ≤ j + v := by
      apply le_trans (mul_le_of_le_one_right (mul_pos vp f.Cp).le
        (sub_le_self _ (mul_pos f.ht f.sp).le))
      exact mul_le_of_le_one_right vp.le f.Cle
    linarith [mul_le_mul_of_nonneg_right q (add_pos f.sp f.ht).le]
  have u' := mul_le_mul_of_nonneg_left f.alo
    (show 0 ≤ (f.m : ℝ) - i - 1 by linarith)
  have below : f.Y z + f.t * ((f.m : ℝ) - i + 4) < f.M := by
    unfold Frame.M
    linarith only [yh, u', ij, f.shi, f.t_le, f.ht]
  have inside : z ∈ b.region := by
    refine ⟨xp, by linarith, y0, ?_⟩
    unfold Frame.H
    linarith only [below, mul_pos f.ht (show 0 < (f.m : ℝ) - i + 4 by linarith),
      f.pnn, Nat.cast_nonneg (α := ℝ) b.r]
  have left : z.1 ≤ (f.m : ℝ) - i + 4 := by
    have w := b.width.2
    unfold Frame.X at xhi
    linarith only [xhi, w, f.whi, mul_lt_mul_of_pos_left (b.height inside) f.ht,
      f.mhi, f.psmall, f.small]
  refine ⟨inside, xb, ylo, ?_⟩
  rw [f.Z_eq]; linarith [mul_le_mul_of_nonneg_left left f.ht.le]

/-- The two families below the separator contain exactly m² unit squares. -/
theorem lower : Fits f.angles {z | z ∈ b.region ∧ f.Z z < f.M} ((f.m : ℝ) ^ 2) := by
  rw [sq]
  apply Fits.layer f.m f.m f.lowerRow b.lowerCol (fun _ _ => by simp [Frame.lowerRow,
    tileAt, Frame.angles]) (fun _ _ => by simp [lowerCol, tileAt, Frame.angles])
  · intro i j h z hz
    obtain ⟨xp, y, _, x, top⟩ := f.lower_bounds h hz
    have lo := b.width.1
    unfold Frame.w at lo
    have yp := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) f.ap.le
    refine ⟨⟨xp, by linarith [f.pp, Nat.cast_nonneg (α := ℝ) i], yp.trans_lt y, ?_⟩, top⟩
    rw [f.Z_eq] at top
    unfold Frame.H
    linarith [mul_pos f.ht xp, f.pp, Nat.cast_nonneg (α := ℝ) b.r]
  · intro i j h z hz
    obtain ⟨hi,_,_,top⟩ := b.column_bounds h hz
    exact ⟨hi, top⟩
  · exact fun _ _ _ _ _ _ _ => f.lower_unique
  · exact fun _ _ _ _ _ _ _ => b.column_unique
  · intro i j k l h g z hi hk
    obtain ⟨_,_,yt,xr,_⟩ := f.lower_bounds h hi
    obtain ⟨_,xl,yb,_⟩ := b.column_bounds g hk
    rcases le_or_gt i k with e | e
    · linarith only [yt, yb, mul_le_mul_of_nonneg_right
        (show (i : ℝ) ≤ k by exact_mod_cast e) f.ap.le]
    · linarith only [xr, xl, show (k : ℝ) + 1 ≤ i by exact_mod_cast e]

end Block

end SquarePacking.WastedSpace.Staircase
