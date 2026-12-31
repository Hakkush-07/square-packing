module

public import SquarePacking.SquareCovering.Profile.Slab
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Closing the two bands and the integer grid -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Profile

open Construction

variable {a : Timing} {d A L δ H : ℝ}

theorem height_precise (hz : a.z ≤ 1) (gap : 4 * a.z ≤ δ) :
    ∃ (m : ℕ) (H : ℝ), 0 < m ∧ 0 ≤ H ∧ stretch a.z * H + a.z = m ∧
      0 ≤ δ - m + H ∧ δ - m + H ≤ a.z ^ 2 ∧
      δ ≤ a.z ^ 2 * H ∧ a.z ^ 2 * H ≤ 3 * δ := by
  let β := stretch a.z
  have zp := a.zp
  have b : 1 < β := by
    unfold β
    nlinarith only [stretch_one a.z,stretch_sq a.z,sq_pos_of_pos zp]
  have c : β - 1 ≤ a.z := by
    have e : β ^ 2 = 1 + a.z ^ 2 := stretch_sq _
    nlinarith only [e, b, zp]
  have bp := zero_lt_one.trans b
  have pos := sub_pos.mpr b
  let u := (δ - a.z) / (β - 1)
  have ue : u * (β - 1) = δ - a.z := div_mul_cancel₀ _ pos.ne'
  have up : 1 ≤ u := (le_div_iff₀ pos).mpr (by linarith only [gap,c,zp])
  let m := ⌊β * u + a.z⌋₊
  have one : 1 ≤ β * u + a.z := by
    linarith only [mul_le_mul_of_nonneg_left up bp.le,b,zp]
  have mp : 0 < m := Nat.le_floor (by simpa using one)
  let X := (m - a.z : ℝ) / β
  have h : β * X + a.z = m := by unfold X; rw [mul_div_cancel₀ _ bp.ne',sub_add_cancel]
  have xp : 0 ≤ X := div_nonneg (sub_nonneg.mpr (hz.trans (by exact_mod_cast mp))) bp.le
  have le : X ≤ u := (div_le_iff₀' bp).mpr (by
    linarith only [show (m : ℝ) ≤ β * u + a.z from Nat.floor_le (zero_le_one.trans one)])
  have lo : u - 1 ≤ X := by
    apply le_of_mul_le_mul_left _ bp
    linarith only [h,b,show β * u + a.z < m + 1 from Nat.lt_floor_add_one _]
  have low : 0 ≤ δ - m + X := by
    linarith only [ue,h,mul_le_mul_of_nonneg_right le pos.le]
  have high : δ - m + X ≤ a.z := by
    linarith only [ue,h,mul_le_mul_of_nonneg_right lo pos.le,c]
  refine ⟨m,X,mp,xp,h,low,?_,?_,?_⟩
  · have e : β ^ 2 = 1 + a.z ^ 2 := stretch_sq _
    linarith only [ue,h,mul_le_mul_of_nonneg_right lo pos.le,e,sq_nonneg (β - 1),b]
  · have x := mul_nonneg (sub_nonneg.mpr b.le) xp
    have e : β ^ 2 = 1 + a.z ^ 2 := stretch_sq _
    linarith only [h,high,gap,congrArg (· * X) e,mul_nonneg (sq_nonneg (β - 1)) xp]
  · have e : β ^ 2 = 1 + a.z ^ 2 := stretch_sq _
    linarith only [h,low,zp,congrArg (· * X) e,
      mul_le_mul_of_nonneg_right (show β ≤ 2 by linarith only [hz,c]) (mul_nonneg pos.le xp)]

theorem height (hz : a.z ≤ 1) (gap : 4 * a.z ≤ δ) :
    ∃ (m : ℕ) (H : ℝ), 0 < m ∧ 0 ≤ H ∧ stretch a.z * H + a.z = m ∧
      0 ≤ δ - m + H ∧ δ - m + H ≤ a.z ∧
      δ ≤ a.z ^ 2 * H ∧ a.z ^ 2 * H ≤ 3 * δ := by
  obtain ⟨m,X,mp,xp,eq,lo,hi,l,r⟩ := height_precise hz gap
  exact ⟨m,X,mp,xp,eq,lo,by linarith only [hi,mul_le_mul_of_nonneg_left hz a.zp.le],l,r⟩

/-- Use the same stack of tilted tiles with any cost estimate for its two ends. -/
theorem two_ends {D E X : ℝ} {m : ℕ} (big : 1 ≤ D) (hp : 0 < H) (hm : 0 < m)
    (he : stretch a.z * H + a.z = m)
    (price : ∀ {r : ℝ}, 20 * D ≤ r → r ≤ 22 * D →
      Build univ (r * H + a.z * H ^ 2 / 2 + E) (wall r a.z H))
    (wide : 40 * D + a.z * H + stretch a.z ≤ X) :
    Build univ (X * H + X * a.z + 2 * E) (box X H) := by
  have dp := zero_lt_one.trans_le big
  have hz := a.zp
  have hb := stretch_pos a.z
  have one := stretch_one a.z
  have b : stretch a.z ≤ 2 := by
    nlinarith only [one,stretch_sq a.z,hz,show a.z ≤ 1 by linarith only [a.zt,a.small]]
  let w := 20 * D
  let v := (X - 2 * w - a.z * H) / stretch a.z
  have vp : 1 ≤ v := (le_div_iff₀ hb).mpr (by unfold w; linarith only [wide])
  let J := ⌊v⌋₊
  have jp : 0 < J := Nat.le_floor (by simpa using vp)
  let u := X - w - J * stretch a.z - a.z * H
  have low : w ≤ u := by
    unfold u
    linarith only [(le_div_iff₀ hb).mp (show (J : ℝ) ≤ v from Nat.floor_le (zero_le_one.trans vp))]
  have high : u ≤ 22 * D := by
    have e := (div_lt_iff₀ hb).mp (show v < J + 1 from Nat.lt_floor_add_one _)
    unfold u
    unfold w at e ⊢
    linarith only [e,b,big]
  have eq : X = w + J * stretch a.z + u + a.z * H := by unfold u; ring
  have left := price (le_refl w) (by unfold w; linarith only [dp])
  have right := (price low high).halfTurn X H
  have mid := Build.stacks (A := univ) (mem_univ _) hz.le hb (stretch_sq _) w 0 jp hm he.le
  refine ((left.union mid).union right).mono ?_ ?_
  · have jx : (J : ℝ) ≤ X := by
      linarith only [eq,low,mul_le_mul_of_nonneg_left one (Nat.cast_nonneg J),
        show 0 < w by unfold w; positivity,mul_pos hz hp]
    linarith only [congrArg (· * H) eq,congrArg ((J : ℝ) * ·) he,
      mul_le_mul_of_nonneg_right jx hz.le]
  rintro x y ⟨⟨hx,xX⟩,hy,yH⟩
  rcases le_total (x - a.z * y) w with f | f
  · exact Or.inl (Or.inl ⟨hx, by linarith only [f], hy,yH⟩)
  rcases le_total (x - a.z * y) (w + J * stretch a.z) with e | e
  · exact Or.inl (Or.inr ⟨⟨f,e⟩,hy,by simpa using yH⟩)
  · exact Or.inr ⟨sub_nonneg.mpr xX, by linarith only [eq,e], sub_nonneg.mpr yH,sub_le_self _ hy⟩

theorem band (hd : 1000000 ≤ d) (scale : a.t * d ^ 2 = 1)
    (tall : 100 ≤ a.t ^ 2 * H) (bound : a.t ^ 3 * H ≤ 1 / 1000)
    {m : ℕ} (hm : 0 < m) (he : stretch a.z * H + a.z = m)
    (far : d ^ 3 ≤ A) (cost : a.t * H ≤ 3 * A) (pen : d ^ 4 * (m - H) ≤ A)
    {X : ℝ} (wide : 40 * d ^ 4 + a.z * H + stretch a.z ≤ X) :
    Build univ (X * H + X * a.z + 1000000000000 * A) (box X H) := by
  have dp : 0 < d := by linarith only [hd]
  have hz := a.zp
  have hp := pos_of_mul_pos_right (by linarith only [tall] : 0 < a.t ^ 2 * H) (sq_nonneg _)
  have one := stretch_one a.z
  have ce : H ≤ m := by linarith only [he,hz,mul_le_mul_of_nonneg_right one hp.le]
  let w := 20 * d ^ 4
  have price {r : ℝ} (wl : w ≤ r) (wr : r ≤ 22 * d ^ 4) :
      Build univ (r * H + a.z * H ^ 2 / 2 + 450000000000 * A) (wall r a.z H) := by
    have room : 20 ≤ a.t ^ 2 * r := by
      unfold w at wl
      linarith only [mul_le_mul_of_nonneg_left wl (sq_nonneg a.t),congrArg (· ^ 2) scale]
    refine (slab hd scale room tall bound ce).mono ?_ (fun _ _ p => p)
    linarith only [cost,far,pen,pow_pos dp 3,
      mul_le_mul_of_nonneg_right wr (sub_nonneg.mpr ce)]
  refine (two_ends (D := d ^ 4) (one_le_pow₀ (by linarith)) hp hm he price wide).mono
    ?_ (fun _ _ p => p)
  linarith only [far,pow_pos dp 3]

end SquarePacking.SquareCovering.Profile
