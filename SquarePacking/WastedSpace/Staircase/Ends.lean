module

public import SquarePacking.WastedSpace.Staircase.Lower
public import SquarePacking.WastedSpace.Staircase.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Packing the ends of a band

Repeat the full two-layer block down a decreasing remaining height.
The two upright columns make the next width independent of that height.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.Staircase

namespace Fits

theorem columns {A : Set ℝ} (ha : 0 ∈ A) (w : ℕ) {h : ℝ} (hp : 0 ≤ h) :
    Fits A (box w h) (w * (h - 1)) := by
  apply (grid ha w ⌊h⌋₊).mono
  · rintro z ⟨a,b,c,d⟩
    exact ⟨a,b,c,d.trans_le (Nat.floor_le hp)⟩
  · exact mul_le_mul_of_nonneg_left (by linarith [Nat.lt_floor_add_one h]) (Nat.cast_nonneg _)

theorem rectangle {A : Set ℝ} (ha : 0 ∈ A) {w h : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h) :
    Fits A (box w h) (w * h - w - h) := by
  apply (columns ha ⌊w⌋₊ hh).mono
  · rintro z ⟨a,b,c,d⟩
    exact ⟨a,b.trans_le (Nat.floor_le hw),c,d⟩
  · linarith [Nat.floor_le hw, mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one w).le hh]

end Fits

namespace Frame

variable (f : Frame)

/-- The part above the cut through the current origin, in local coordinates. -/
def rest (W h : ℝ) : Set Point := {z | 0 < z.1 ∧ f.X z < W ∧ 0 < f.Y z ∧ z.2 < h}

theorem zero_mem : 0 ∈ f.angles := by simp [angles]

private theorem base {W h : ℝ} (hW : W ∈ Ico f.w (f.w + f.t)) (lo : f.m ≤ h) (hi : h ≤ 4 * f.m) :
    Fits f.angles (f.rest W h) (f.area W h - 10 * f.m ^ 2 * f.p - 50 * h * f.p) := by
  have w : 0 ≤ (f.m : ℝ) - 1 := by linarith [f.mlarge]
  have small : f.s ≤ 1 := by linarith [f.shi, f.psmall]
  have h0 : 0 ≤ h - f.s * f.m := by
    linarith [mul_le_mul_of_nonneg_right small (Nat.cast_nonneg f.m)]
  apply Fits.lower ((Fits.rectangle f.zero_mem w h0).move 0 (f.s * f.m) ?_)
  · have hp := (Nat.cast_nonneg _).trans lo
    have th : f.t * h ≤ 5 := by
      linarith [mul_le_mul_of_nonneg_left hi f.ht.le, f.mhi, f.small]
    have pm := mul_le_mul_of_nonneg_left f.mp (Nat.cast_nonneg f.m)
    unfold area
    linarith only [mul_le_mul_of_nonneg_right (f.width_le hW.2) hp,
      mul_le_mul_of_nonneg_right th hp, hi, pm, mul_nonneg hp f.pnn, f.mlarge,
      mul_le_mul_of_nonneg_left f.shi (sq_nonneg (f.m : ℝ)),
      mul_nonneg f.sp.le (Nat.cast_nonneg f.m)]
  · rintro z ⟨x,x',y,y'⟩
    have yp := add_pos_of_nonneg_of_pos (mul_nonneg f.sp.le (Nat.cast_nonneg f.m)) y
    simp only [rest, X, Y, mem_ofPred_eq, zero_add]
    exact ⟨x, by linarith [mul_pos f.ht yp, hW.1, f.wlo, f.pp],
      by linarith [mul_lt_mul_of_pos_left x' f.sp, f.sp], by linarith⟩

end Frame

namespace Block

variable {f : Frame} (b : Block f)

/-- The complete block with all four families at just three angles. -/
theorem fits : Fits f.angles b.region b.count :=
  b.lower.add b.upper (fun _ hz => hz.1) (fun _ hz => hz.1)
    (fun _ hu hv => (not_lt_of_ge hu.2.le) hv.2)

private theorem step {h : ℝ} (hh : 4 * f.m ≤ h)
    (next : Fits f.angles (f.rest (b.W - 2 + f.t * f.rise b.r) (h - f.rise b.r))
      (f.area (b.W - 2 + f.t * f.rise b.r) (h - f.rise b.r) -
        10 * f.m ^ 2 * f.p - 50 * (h - f.rise b.r) * f.p)) :
    Fits f.angles (f.rest b.W h) (f.area b.W h - 10 * f.m ^ 2 * f.p - 50 * h * f.p) := by
  let top := {z | z ∈ f.rest b.W h ∧ f.H b.r < f.Y z}
  let left := {z | z ∈ top ∧ z.1 < 2}
  let right := {z | z ∈ top ∧ 2 < z.1}
  have h0 : 0 ≤ h - f.rise b.r := by linarith [b.rise_le, f.mlarge]
  have strip : Fits f.angles left (2 * (h - f.rise b.r - 1)) := by
    have g := Fits.columns f.zero_mem 2 h0
    rw [Nat.cast_ofNat] at g
    apply g.move 0 (f.rise b.r)
    rintro z ⟨x,x',y,y'⟩
    simp only [left, top, Frame.rest, Frame.X, Frame.Y, mem_ofPred_eq, zero_add]
    have yp : 0 < f.rise b.r + z.2 := by linarith [b.rise_ge, f.mlarge]
    have e : f.H b.r < f.rise b.r + z.2 - f.s * z.1 := by
      unfold Frame.rise; linarith [mul_lt_mul_of_pos_left x' f.sp]
    have ph : 0 < f.H b.r := by
      unfold Frame.H; linarith [f.Mlo, f.mlarge, f.pp, Nat.cast_nonneg (α := ℝ) b.r]
    exact ⟨⟨⟨x, by linarith [f.width_pos b.width.1, mul_pos f.ht yp],
      ph.trans e, by linarith⟩, e⟩, x'⟩
  have moved : ∀ z ∈ f.rest (b.W - 2 + f.t * f.rise b.r) (h - f.rise b.r),
      (2 + z.1, f.rise b.r + z.2) ∈ right := by
    rintro z ⟨x,x',y,y'⟩
    simp only [right, top, Frame.rest, Frame.X, Frame.Y, mem_ofPred_eq]
    have ph : 0 < f.H b.r := by
      unfold Frame.H; linarith [f.Mlo, f.mlarge, f.pp, Nat.cast_nonneg (α := ℝ) b.r]
    unfold Frame.X at x'
    unfold Frame.Y at y
    unfold Frame.rise at *
    exact ⟨⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩, by linarith⟩
  have up := strip.add (T := top) (next.move 2 (f.rise b.r) moved)
    (fun _ hz => hz.1) (fun _ hz => hz.1) (fun _ hl hr => (not_lt_of_ge hl.2.le) hr.2)
  have sub : b.region ⊆ f.rest b.W h := fun z hz =>
    ⟨hz.1, hz.2.1, hz.2.2.1, (b.height hz).trans_le hh⟩
  apply (b.fits.add up sub (fun _ hz => hz.1)
    (fun _ low high => (not_lt_of_ge low.2.2.2.le) high.2)).lower
  linarith only [b.area_step h, mul_le_mul_of_nonneg_right b.rise_ge f.pnn, f.mp]

end Block

namespace Frame

variable (f : Frame)

private theorem repeat_aux (n : ℕ) {W h : ℝ} (hW : W ∈ Ico f.w (f.w + f.t))
    (lo : f.m ≤ h) (hi : h ≤ (n + 4 : ℝ) * f.m) :
    Fits f.angles (f.rest W h) (f.area W h - 10 * f.m ^ 2 * f.p - 50 * h * f.p) := by
  induction n generalizing W h with
  | zero =>
    rw [Nat.cast_zero, zero_add] at hi
    exact f.base hW lo hi
  | succ n ih =>
    rcases le_total h (4 * f.m) with h' | h'
    · exact f.base hW lo h'
    obtain ⟨b,rfl⟩ := Block.choose hW
    apply b.step h'
    apply ih b.reset
    · linarith [b.rise_le, f.mlarge]
    · rw [Nat.cast_succ] at hi
      linarith [b.rise_ge]

/-- Start one unit from the left wall, using the height of an initial grid
to place the first block at the left endpoint of its reset interval. -/
theorem end_fits {W h : ℝ} (hW : W ∈ Icc f.w (f.w + 1)) (hh : 2 * f.m ≤ h) :
    Fits f.angles (f.trapezoid W h)
      (f.area W h - 11 * f.m ^ 2 * f.p - 50 * h * f.p) := by
  let y := (1 + f.w - W) / f.t
  have y0 : 0 ≤ y := div_nonneg (by linarith [hW.2]) f.ht.le
  have yl : y ≤ f.m := by
    unfold y; rw [div_le_iff₀ f.ht]; linarith [f.mlo, hW.1]
  have ty : f.t * y = 1 + f.w - W := mul_div_cancel₀ _ f.ht.ne'
  have lo : (f.m : ℝ) ≤ h - y := by linarith
  have h0 : 0 ≤ h := by linarith [f.mlarge]
  obtain ⟨n,hn⟩ := exists_nat_ge ((h-y) / f.m)
  have hm : (0 : ℝ) < f.m := by linarith [f.mlarge]
  have main := f.repeat_aux n (show f.w ∈ Ico f.w (f.w + f.t) from
    ⟨le_rfl, by linarith [f.ht]⟩) lo (by linarith [(div_le_iff₀ hm).mp hn])
  let right := {z | z ∈ f.trapezoid W h ∧ 1 < z.1}
  let left := {z | z ∈ f.trapezoid W h ∧ z.1 < 1}
  let bottom := {z | z ∈ right ∧ z.2 < y}
  let above := {z | z ∈ right ∧ y < z.2}
  have st : Fits f.angles left (h - 1) := by
    have col := Fits.columns f.zero_mem 1 h0
    rw [Nat.cast_one, one_mul] at col
    apply col.mono _ le_rfl
    rintro z ⟨x,x',z0,zh⟩
    exact ⟨⟨x, by unfold X; linarith [f.width_pos hW.1, mul_pos f.ht z0], z0, zh⟩, x'⟩
  have before : Fits f.angles bottom
      (((f.m : ℝ) - 2) * y - ((f.m : ℝ) - 2) - y) := by
    apply (Fits.rectangle f.zero_mem (by linarith [f.mlarge]) y0).move 1 0
    rintro z ⟨x,x',z0,zy⟩
    simp only [bottom, right, trapezoid, X, mem_ofPred_eq, zero_add]
    exact ⟨⟨⟨by linarith, by linarith [mul_pos f.ht z0, f.wlo, f.pp, hW.1], z0,
      by linarith⟩, by linarith⟩, zy⟩
  have shift : ∀ z ∈ f.rest f.w (h-y), (1 + z.1, y + z.2) ∈ above := by
    rintro z ⟨x,hx,hy,zh⟩
    unfold X at hx
    unfold Y at hy
    simp only [above, right, trapezoid, X, mem_ofPred_eq]
    have zp : 0 < z.2 := by linarith [mul_pos f.sp x]
    exact ⟨⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩, by linarith⟩
  have more := before.add (T := right) (main.move 1 y shift)
    (fun _ hz => hz.1) (fun _ hz => hz.1) (fun _ hb ht => (not_lt_of_ge hb.2.le) ht.2)
  apply (st.add (T := f.trapezoid W h) more (fun _ hz => hz.1)
    (fun _ hz => hz.1) (fun _ hl hr => (not_lt_of_ge hl.2.le) hr.2)).lower
  have split : f.area W h = h + (W - 1) * y + f.t * y ^ 2 / 2 + f.area f.w (h-y) := by
    unfold area
    linear_combination (h-y) * ty
  have w : W ≤ f.m + 1 := by linarith [hW.2,f.whi,f.psmall]
  have ty' : f.t * y ≤ 1 := by linarith [hW.1]
  rw [split]
  linarith only [mul_le_mul_of_nonneg_right w y0, mul_le_mul_of_nonneg_right ty' y0,
    mul_nonneg y0 f.pnn, yl, f.mlarge, mul_le_mul_of_nonneg_left f.mp hm.le]

end Frame

end SquarePacking.WastedSpace.Staircase
