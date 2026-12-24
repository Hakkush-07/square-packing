module

public import SquarePacking.WastedSpace.Staircase.Regions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tilted rows with upright end columns

Use the projection c y - s x on the normal to a row. Each row gets an
open interval of length one. The two outside half-planes hold the caps.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.TiltedRows

open Real Set WastedSpace.Staircase

/-- Width of a row containing b + 1 squares. -/
def width (b : ℕ) (c s : ℝ) := (b + 1 : ℝ) * c + s

/-- Height available over the column indexed i from the right, starting at zero. -/
def rise (b : ℕ) (c s : ℝ) (i : ℕ) :=
  (((b : ℝ) + 1) * c - (i + 1)) * s / c

def cap (b : ℕ) (c s u : ℝ) : ℕ :=
  ∑ i ∈ Finset.range b, ⌊u + rise b c s i⌋₊

/-- The height inequality after multiplying by c. Adding R rows costs R. -/
def room (b : ℕ) (c s L u v : ℝ) :=
  c * (L - u - v) - (b + 1 : ℝ) * s * c + s ^ 2

private def normal (c s : ℝ) (p : Point) := c * p.2 - s * p.1

private def rowTile (c s u : ℝ) (r i : ℕ) :=
  tileAt (arccos c) (s + i * c) (u + r / c + i * s)

private theorem coordinates {c s u : ℝ} {r i : ℕ} {p : Point}
    (hc : 0 < c) (hs : 0 < s) (unit : c ^ 2 + s ^ 2 = 1)
    (h : p ∈ (rowTile c s u r i).openTile) :
    ∃ x y : ℝ, 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧
      p.1 = s + (i + x) * c - y * s ∧ p.2 = u + r / c + (i + x) * s + y * c ∧
      normal c s p = c * u - s ^ 2 + r + y := by
  obtain ⟨x,y,hx,hx',hy,hy',px,py⟩ := inside_tile h
  rw [cos_arccos (by linarith : -1 ≤ c) (by nlinarith), sin_arccos,
    show 1 - c ^ 2 = s ^ 2 by linarith, sqrt_sq hs.le] at px py
  refine ⟨x,y,hx,hx',hy,hy',by linarith,by linarith,?_⟩
  unfold normal
  rw [px,py]
  linear_combination y * unit + div_mul_cancel₀ (r : ℝ) hc.ne'

private theorem rows {A : Set ℝ} {b R : ℕ} {c s L u v : ℝ}
    (ang : arccos c ∈ A) (hc : 0 < c) (hs : 0 < s) (unit : c ^ 2 + s ^ 2 = 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (size : (R : ℝ) ≤ room b c s L u v) :
    Fits A {p ∈ box (width b c s) L |
      c * u - s ^ 2 < normal c s p ∧ normal c s p < c * u - s ^ 2 + R}
      (((b : ℝ) + 1) * R) := by
  let f (j : Fin R × Fin (b+1)) := rowTile c s u j.1 j.2
  apply Fits.of_family f (by simp [mul_comm]) (fun _ => ang)
  · rintro ⟨r,i⟩ p h
    obtain ⟨x,y,hx,hx',hy,hy',px,py,pr⟩ := coordinates hc hs unit h
    have ir : (i : ℝ) + x < b + 1 := by
      have : (i : ℝ) ≤ b := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      linarith
    have rr : (r : ℝ) + 1 ≤ R := by exact_mod_cast r.isLt
    have last : p.2 < L := by
      apply lt_of_mul_lt_mul_left _ hc.le
      rw [py]
      unfold room at size
      linarith only [size, rr, mul_nonneg hc.le hv, unit,
        mul_lt_mul_of_pos_right ir (mul_pos hs hc),
        mul_lt_mul_of_pos_right hy' (sq_pos_of_pos hc), div_mul_cancel₀ (r : ℝ) hc.ne']
    refine ⟨⟨?_, ?_, ?_, last⟩, ?_, ?_⟩
    · rw [px]
      linarith only [mul_lt_mul_of_pos_right hy' hs, show 0 < ((i : ℝ) + x) * c by positivity]
    · rw [px, width]
      linarith only [mul_lt_mul_of_pos_right ir hc, mul_pos hy hs]
    · rw [py]; positivity
    · linarith only [pr, hy, Nat.cast_nonneg (α := ℝ) r.val]
    · linarith only [pr, hy', rr]
  · rintro ⟨r,i⟩ ⟨t,j⟩ p h g
    obtain ⟨x,y,hx,hx',hy,hy',px,_,pr⟩ := coordinates hc hs unit h
    obtain ⟨z,w,hz,hz',hw,hw',pz,_,pt⟩ := coordinates hc hs unit g
    have rt : r = t := Fin.ext (index_eq hy hy' hw hw' (by linarith only [pr, pt]))
    subst t
    have yw : y = w := by linarith only [pr, pt]
    subst w
    exact Prod.ext rfl (Fin.ext (index_eq hx hx' hz hz' (mul_right_cancel₀ hc.ne'
      (by linarith only [px, pz]))))

private theorem bottom {A : Set ℝ} {b R : ℕ} {c s L u v : ℝ}
    (zero : 0 ∈ A) (hc : 0 < c) (hs : 0 < s) (unit : c ^ 2 + s ^ 2 = 1)
    (wide : (b : ℝ) ≤ (b + 1 : ℝ) * c) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (positive : 1 ≤ R) (size : (R : ℝ) ≤ room b c s L u v) :
    Fits A {p ∈ box (width b c s) L | normal c s p < c * u - s ^ 2} (cap b c s u) := by
  let w := width b c s
  let f (i : Fin b) := ⌊u + rise b c s i⌋₊
  let cell (j : Σ i : Fin b, Fin (f i)) := tileAt 0 (w - (j.1 + 1 : ℝ)) j.2
  apply Fits.of_family cell _ (fun _ => zero)
  · rintro ⟨i,j⟩ p h
    obtain ⟨x,y,hx,hx',hy,hy',px,py⟩ := inside_tile h
    simp only [cos_zero, sin_zero, mul_one, mul_zero, sub_zero, add_zero] at px py
    have ib : (i : ℝ) + 1 ≤ b := by exact_mod_cast i.isLt
    have yb : p.2 < u + rise b c s i := by
      have j1 : (j : ℝ) + 1 ≤ f i := by exact_mod_cast j.isLt
      have fr : (f i : ℝ) ≤ u + rise b c s i :=
        Nat.floor_le (add_nonneg hu (div_nonneg
          (mul_nonneg (sub_nonneg.mpr (ib.trans wide)) hs.le) hc.le))
      linarith
    have below : normal c s p < c * u - s ^ 2 := by
      unfold rise at yb
      unfold normal
      have t := (lt_div_iff₀ hc).mp (show p.2 - u < _ / c from sub_lt_iff_lt_add'.mpr yb)
      change p.1 = width b c s - ((i : ℝ) + 1) + x at px
      rw [px, width]
      linarith only [t, mul_pos hs hx]
    have xw : p.1 < width b c s := by
      change p.1 < w
      linarith only [px, hx', Nat.cast_nonneg (α := ℝ) i.val]
    refine ⟨⟨?_, xw, ?_, ?_⟩, below⟩
    · change p.1 = width b c s - ((i : ℝ) + 1) + x at px
      rw [px, width]
      linarith
    · linarith only [py, hy, Nat.cast_nonneg (α := ℝ) j.val]
    · apply lt_of_mul_lt_mul_left _ hc.le
      unfold normal at below
      unfold room at size
      have x := mul_lt_mul_of_pos_left xw hs
      unfold width at x
      linarith only [x, below, size, mul_nonneg hc.le hv,
        show (1 : ℝ) ≤ R by exact_mod_cast positive, unit, sq_nonneg c]
  · rintro ⟨i,j⟩ ⟨k,l⟩ p h g
    obtain ⟨x,y,hx,hx',hy,hy',px,py⟩ := inside_tile h
    obtain ⟨z,a,hz,hz',ha,ha',pz,pa⟩ := inside_tile g
    simp only [cos_zero, sin_zero, mul_one, mul_zero, sub_zero, add_zero] at px py pz pa
    have eq : i = k := Fin.ext (index_eq hz hz' hx hx' (by linarith only [px, pz]))
    subst k
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (index_eq hy hy' ha ha' (py.symm.trans pa))))
  · simp only [Fintype.card_sigma, Fintype.card_fin, cap]
    rw [← Fin.sum_univ_eq_sum_range (fun i => ⌊u + rise b c s i⌋₊)]

/-- Place both caps and all rows. A separate height budget allows either
dimension of the actual packing to be padded later. -/
theorem strip {A : Set ℝ} {b R : ℕ} {c s L u v : ℝ}
    (zero : 0 ∈ A) (ang : arccos c ∈ A)
    (hc : 0 < c) (hs : 0 < s) (unit : c ^ 2 + s ^ 2 = 1)
    (wide : (b : ℝ) ≤ (b + 1 : ℝ) * c) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (positive : 1 ≤ R) (size : (R : ℝ) ≤ room b c s L u v) :
    Fits A (box (width b c s) L)
      (((b : ℝ) + 1) * R + cap b c s u + cap b c s v) := by
  let U := box (width b c s) L
  let B := c * u - s ^ 2
  let D := {p ∈ U | normal c s p < B + R}
  have base : Fits A D (((b : ℝ) + 1) * R + cap b c s u) := by
    apply (rows ang hc hs unit hu hv size).add (bottom zero hc hs unit wide hu hv positive size)
    · exact fun _ h => ⟨h.1,h.2.2⟩
    · exact fun _ h => ⟨h.1,h.2.trans_le (le_add_of_nonneg_right (by positivity))⟩
    · exact fun _ h g => h.2.1.not_ge g.2.le
  have high : Fits A {p ∈ U | B + R < normal c s p} (cap b c s v) := by
    have flip : (R : ℝ) ≤ room b c s L v u := by unfold room at *; linarith
    apply (bottom zero hc hs unit wide hv hu positive flip).halfTurn (width b c s) L
    rintro p ⟨⟨x,x',y,y'⟩,lt⟩
    refine ⟨⟨sub_pos.mpr x',sub_lt_self _ x,sub_pos.mpr y',sub_lt_self _ y⟩, ?_⟩
    dsimp [B, normal, width] at lt ⊢
    unfold room at size
    linarith only [lt, size]
  exact base.add high (fun _ h => h.1) (fun _ h => h.1) (fun _ h g => h.2.not_ge g.2.le)

end SquarePacking.TiltedRows
