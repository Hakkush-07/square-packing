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

theorem Frame.zero_mem (f : Frame) : 0 ∈ f.angles := by simp [angles]

theorem Block.fits {f : Frame} (b : Block f) : Fits f.angles b.region b.count :=
  b.lower.add b.upper (fun _ hz => hz.1) (fun _ hz => hz.1)
    (fun _ hu hv => (not_lt_of_ge hu.2.le) hv.2)

/-- The slope of a wall can be smaller than the column slope while
the tile angles stay fixed. The block size must span at least one
unit of width at the actual slope. -/
structure Wall (f : Frame) where
  ν : ℝ
  pos : 0 < ν
  le : ν ≤ f.t
  wide : 1 ≤ ν * f.m

namespace Wall

variable {f : Frame} (g : Wall f)

/-- Extra width to allow for the change of slope over one block. -/
def pad := 4 * f.m * (f.t - g.ν)

theorem pad_nn : 0 ≤ g.pad :=
  mul_nonneg (by positivity) (sub_nonneg.mpr g.le)

theorem pad_le : g.pad ≤ 2 * f.p := by
  unfold pad; linarith only [g.wide, f.mhi]

def area (W h : ℝ) := (W + g.pad) * h + g.ν * h ^ 2 / 2

def rest (W h : ℝ) : Set Point :=
  {z | 0 < z.1 ∧ z.1 - g.ν * z.2 < W + g.pad ∧ 0 < f.Y z ∧ z.2 < h}

def trap (W h : ℝ) : Set Point :=
  {z | 0 < z.1 ∧ z.1 - g.ν * z.2 < W + g.pad ∧ 0 < z.2 ∧ z.2 < h}

theorem width_le {W : ℝ} (h : W < f.w + g.ν) : W + g.pad ≤ f.m := by
  linarith [f.whi, g.pad_le, g.le, f.psmall, f.small]

private theorem base {W h : ℝ} (hW : W ∈ Ico f.w (f.w + g.ν)) (lo : f.m ≤ h) (hi : h ≤ 4 * f.m) :
    Fits f.angles (g.rest W h) (g.area W h - 10 * f.m ^ 2 * f.p - 50 * h * f.p) := by
  have w : 0 ≤ (f.m : ℝ) - 1 := by linarith [f.mlarge]
  have small : f.s ≤ 1 := by linarith [f.shi, f.psmall]
  have h0 : 0 ≤ h - f.s * f.m := by
    linarith [mul_le_mul_of_nonneg_right small (Nat.cast_nonneg f.m)]
  apply Fits.lower ((Fits.rectangle f.zero_mem w h0).move 0 (f.s * f.m) ?_)
  · have hp := (Nat.cast_nonneg _).trans lo
    have th : g.ν * h ≤ 5 := by
      linarith [mul_le_mul_of_nonneg_left hi g.pos.le,
        mul_le_mul_of_nonneg_right g.le (Nat.cast_nonneg f.m),
        f.mhi, f.psmall]
    have pm := mul_le_mul_of_nonneg_left f.mp (Nat.cast_nonneg f.m)
    unfold area
    linarith only [mul_le_mul_of_nonneg_right (g.width_le hW.2) hp,
      mul_le_mul_of_nonneg_right th hp, hi, pm, mul_nonneg hp f.pnn, f.mlarge,
      mul_le_mul_of_nonneg_left f.shi (sq_nonneg (f.m : ℝ)),
      mul_nonneg f.sp.le (Nat.cast_nonneg f.m)]
  · rintro z ⟨x,x',y,y'⟩
    have yp := add_pos_of_nonneg_of_pos (mul_nonneg f.sp.le (Nat.cast_nonneg f.m)) y
    simp only [rest, Frame.Y, mem_ofPred_eq, zero_add]
    exact ⟨x, by linarith [mul_pos g.pos yp, g.pad_nn, hW.1, f.wlo, f.pp],
      by linarith [mul_lt_mul_of_pos_left x' f.sp, f.sp], by linarith⟩

private theorem step (b : Block f)
    (reset : b.W - 2 + g.ν * f.rise b.r ∈ Ico f.w (f.w + g.ν)) {h : ℝ} (hh : 4 * f.m ≤ h)
    (next : Fits f.angles (g.rest (b.W - 2 + g.ν * f.rise b.r) (h - f.rise b.r))
      (g.area (b.W - 2 + g.ν * f.rise b.r) (h - f.rise b.r) -
        10 * f.m ^ 2 * f.p - 50 * (h - f.rise b.r) * f.p)) :
    Fits f.angles (g.rest b.W h) (g.area b.W h - 10 * f.m ^ 2 * f.p - 50 * h * f.p) := by
  let top := {z | z ∈ g.rest b.W h ∧ f.H b.r < f.Y z}
  let left := {z | z ∈ top ∧ z.1 < 2}
  let right := {z | z ∈ top ∧ 2 < z.1}
  have h0 : 0 ≤ h - f.rise b.r := by linarith [b.rise_le, f.mlarge]
  have strip : Fits f.angles left (2 * (h - f.rise b.r - 1)) := by
    have col := Fits.columns f.zero_mem 2 h0
    rw [Nat.cast_ofNat] at col
    apply col.move 0 (f.rise b.r)
    rintro z ⟨x,x',y,y'⟩
    simp only [left, top, rest, Frame.Y, mem_ofPred_eq, zero_add]
    have yp : 0 < f.rise b.r + z.2 := by linarith [b.rise_ge, f.mlarge]
    have e : f.H b.r < f.rise b.r + z.2 - f.s * z.1 := by
      unfold Frame.rise; linarith [mul_lt_mul_of_pos_left x' f.sp]
    have ph : 0 < f.H b.r := by
      unfold Frame.H; linarith [f.Mlo, f.mlarge, f.pp, Nat.cast_nonneg (α := ℝ) b.r]
    exact ⟨⟨⟨x, by linarith [f.width_pos b.width.1, mul_pos g.pos yp, g.pad_nn],
      ph.trans e, by linarith⟩, e⟩, x'⟩
  have moved : ∀ z ∈ g.rest (b.W - 2 + g.ν * f.rise b.r) (h - f.rise b.r),
      (2 + z.1, f.rise b.r + z.2) ∈ right := by
    rintro z ⟨x,x',y,y'⟩
    simp only [right, top, rest, Frame.Y, mem_ofPred_eq]
    have ph : 0 < f.H b.r := by
      unfold Frame.H; linarith [f.Mlo, f.mlarge, f.pp, Nat.cast_nonneg (α := ℝ) b.r]
    unfold Frame.Y at y
    unfold Frame.rise at *
    exact ⟨⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩, by linarith⟩
  have up := strip.add (T := top) (next.move 2 (f.rise b.r) moved)
    (fun _ hz => hz.1) (fun _ hz => hz.1) (fun _ hl hr => (not_lt_of_ge hl.2.le) hr.2)
  have sub : b.region ⊆ g.rest b.W h := fun z hz =>
    ⟨hz.1, by
      have t := mul_le_mul_of_nonneg_right (b.height hz).le (sub_nonneg.mpr g.le)
      have a := hz.2.1
      unfold Frame.X at a
      unfold pad
      linarith only [a, t], hz.2.2.1, (b.height hz).trans_le hh⟩
  apply (b.fits.add up sub (fun _ hz => hz.1)
    (fun _ low high => (not_lt_of_ge low.2.2.2.le) high.2)).lower
  have loss := b.area_step h g.le (A := b.W + g.pad)
    (by linarith [b.width.2, f.whi, g.pad_le, f.t_le, f.ht])
    (by linarith [reset.2, b.width.1])
  unfold area
  linarith only [loss, mul_le_mul_of_nonneg_right b.rise_ge f.pnn, f.mp]

private theorem repeat_aux (n : ℕ) {W h : ℝ} (hW : W ∈ Ico f.w (f.w + g.ν))
    (lo : f.m ≤ h) (hi : h ≤ (n + 4 : ℝ) * f.m) :
    Fits f.angles (g.rest W h) (g.area W h - 10 * f.m ^ 2 * f.p - 50 * h * f.p) := by
  induction n generalizing W h with
  | zero =>
    rw [Nat.cast_zero, zero_add] at hi
    exact g.base hW lo hi
  | succ n ih =>
    rcases le_total h (4 * f.m) with h' | h'
    · exact g.base hW lo h'
    obtain ⟨b, rfl, reset⟩ := Block.choose g.pos g.le g.wide hW
    apply g.step b reset h'
    apply ih reset
    · linarith [b.rise_le, f.mlarge]
    · rw [Nat.cast_succ] at hi
      linarith [b.rise_ge]

/-- Start one unit from the left wall, using the height of an initial grid
to place the first block at the left endpoint of its reset interval. -/
theorem end_fits {W h : ℝ} (hW : W ∈ Icc f.w (f.w + 1)) (hh : 2 * f.m ≤ h) :
    Fits f.angles (g.trap W h)
      (g.area W h - 11 * f.m ^ 2 * f.p - 50 * h * f.p) := by
  let y := (1 + f.w - W) / g.ν
  have y0 : 0 ≤ y := div_nonneg (by linarith [hW.2]) g.pos.le
  have yl : y ≤ f.m := by
    unfold y; rw [div_le_iff₀ g.pos]; linarith [g.wide, hW.1]
  have ty : g.ν * y = 1 + f.w - W := mul_div_cancel₀ _ g.pos.ne'
  have lo : (f.m : ℝ) ≤ h - y := by linarith
  have h0 : 0 ≤ h := by linarith [f.mlarge]
  obtain ⟨n,hn⟩ := exists_nat_ge ((h-y) / f.m)
  have hm : (0 : ℝ) < f.m := by linarith [f.mlarge]
  have main := g.repeat_aux n (show f.w ∈ Ico f.w (f.w + g.ν) from
    ⟨le_rfl, by linarith [g.pos]⟩) lo (by linarith [(div_le_iff₀ hm).mp hn])
  let right := {z | z ∈ g.trap W h ∧ 1 < z.1}
  let left := {z | z ∈ g.trap W h ∧ z.1 < 1}
  let bottom := {z | z ∈ right ∧ z.2 < y}
  let above := {z | z ∈ right ∧ y < z.2}
  have st : Fits f.angles left (h - 1) := by
    have col := Fits.columns f.zero_mem 1 h0
    rw [Nat.cast_one, one_mul] at col
    apply col.mono _ le_rfl
    rintro z ⟨x,x',z0,zh⟩
    exact ⟨⟨x, by  linarith [f.width_pos hW.1, g.pad_nn, mul_pos g.pos z0], z0, zh⟩, x'⟩
  have before : Fits f.angles bottom
      (((f.m : ℝ) - 2) * y - ((f.m : ℝ) - 2) - y) := by
    apply (Fits.rectangle f.zero_mem (by linarith [f.mlarge]) y0).move 1 0
    rintro z ⟨x,x',z0,zy⟩
    simp only [bottom, right, trap, mem_ofPred_eq, zero_add]
    exact ⟨⟨⟨by linarith, by linarith [mul_pos g.pos z0, g.pad_nn, f.wlo, f.pp, hW.1], z0,
      by linarith⟩, by linarith⟩, zy⟩
  have shift : ∀ z ∈ g.rest f.w (h-y), (1 + z.1, y + z.2) ∈ above := by
    rintro z ⟨x,hx,hy,zh⟩
    unfold Frame.Y at hy
    simp only [above, right, trap, mem_ofPred_eq]
    have zp : 0 < z.2 := by linarith [mul_pos f.sp x]
    exact ⟨⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩, by linarith⟩
  have more := before.add (T := right) (main.move 1 y shift)
    (fun _ hz => hz.1) (fun _ hz => hz.1) (fun _ hb ht => (not_lt_of_ge hb.2.le) ht.2)
  apply (st.add (T := g.trap W h) more (fun _ hz => hz.1)
    (fun _ hz => hz.1) (fun _ hl hr => (not_lt_of_ge hl.2.le) hr.2)).lower
  have split : g.area W h = h + (W + g.pad - 1) * y + g.ν * y ^ 2 / 2 + g.area f.w (h-y) := by
    unfold area
    linear_combination (h-y) * ty
  have w : W + g.pad ≤ f.m + 1 := by linarith [hW.2, f.whi, f.psmall, g.pad_le]
  have ty' : g.ν * y ≤ 1 := by linarith [hW.1]
  rw [split]
  linarith only [mul_le_mul_of_nonneg_right w y0, mul_le_mul_of_nonneg_right ty' y0,
    mul_nonneg y0 f.pnn, yl, f.mlarge, mul_le_mul_of_nonneg_left f.mp hm.le]

end Wall

/-- The usual ends use the same slope for the wall and the tiles. -/
theorem Frame.end_fits (f : Frame) {W h : ℝ} (hW : W ∈ Icc f.w (f.w + 1)) (hh : 2 * f.m ≤ h) :
    Fits f.angles (f.trapezoid W h)
      (f.area W h - 11 * f.m ^ 2 * f.p - 50 * h * f.p) := by
  let g : Wall f := ⟨f.t, f.ht, le_rfl, f.mlo⟩
  simpa only [Wall.trap, Wall.area, Wall.pad, g, sub_self, mul_zero, add_zero,
    Frame.trapezoid, Frame.X, Frame.area] using g.end_fits hW hh

end SquarePacking.WastedSpace.Staircase
