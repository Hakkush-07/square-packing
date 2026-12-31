module

public import SquarePacking.SquareCovering.Profile.Pieces
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Approximating an arbitrary sloping edge by tuned end covers -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Profile

open Construction

variable {a : Timing} {d v w : ℝ}

/-- Choose an available slope above the requested one. The error is
quadratic in the slope, so it costs only `O(d²)` on a piece of length
at most `d³`. -/
theorem tuned (hd : 1000000 ≤ d) (scale : a.t * d ^ 2 = 1) (lo : a.t ≤ v)
    (hi : v ≤ 3 * a.t) :
    ∃ s : Scale, s.N ≤ d ^ 2 ∧ v ≤ s.z ∧ (s.z - v) * d ^ 4 ≤ 36 ∧ s.r * d = 300 := by
  have dp : 0 < d := by linarith
  have vp := a.pos.trans_le lo
  have sm : v ≤ 1 / 100 := by linarith only [hi, a.small]
  have one : 2 ≤ 1 / v := (le_div_iff₀ vp).mpr (by linarith only [sm])
  let N := ⌊1 / v - 1⌋₊
  have nl : ((N : ℝ) + 1) * v ≤ 1 := by
    apply (le_div_iff₀ vp).mp
    linarith only [show (N : ℝ) ≤ 1 / v - 1 from Nat.floor_le (by linarith only [one])]
  have nu : 1 ≤ ((N : ℝ) + 2) * v := by
    apply (div_le_iff₀ vp).mp
    linarith only [show 1 / v - 1 < (N : ℝ) + 1 from Nat.lt_floor_add_one _]
  have big : 100 ≤ (N : ℝ) := by
    apply le_of_mul_le_mul_right _ vp
    linarith only [nu, hi, a.small]
  have n : (N : ℝ) ≤ d ^ 2 := by
    apply le_of_mul_le_mul_left _ a.pos
    linarith only [nl, vp, scale, mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg N)]
  let r := 300 / d
  have hr : 0 < r := by unfold r; positivity
  have rs : r ≤ 1 / 4 := (div_le_iff₀ dp).mpr (by linarith only [hd])
  let R := (N : ℝ) + 1 / 2 - r
  have rp : 0 < R := by unfold R; linarith only [big, rs]
  let z := 1 / R
  have zp : 0 < z := by unfold z; positivity
  have rz : z * R = 1 := div_mul_cancel₀ _ rp.ne'
  have vn : v ≤ z := by
    apply le_of_mul_le_mul_right _ rp
    unfold R at *
    linarith only [rz, nl, vp, mul_pos hr vp]
  have zv : z ≤ 2 * v := by
    apply le_of_mul_le_mul_right _ rp
    unfold R at *
    linarith only [rz, nu, sm, mul_le_mul_of_nonneg_right rs vp.le]
  have dv : v * d ^ 2 ≤ 3 := by linarith only [scale, mul_le_mul_of_nonneg_right hi (sq_nonneg d)]
  have dz : z * d ^ 2 ≤ 6 := by linarith only [dv, mul_le_mul_of_nonneg_right zv (sq_nonneg d)]
  have gap : z - v ≤ 2 * z * v := by
    have nv := mul_le_mul_of_nonneg_left nu zp.le
    have rv := congrArg (· * v) rz
    unfold R at rv
    linarith only [nv, rv, mul_le_mul_of_nonneg_right rs (mul_pos zp vp).le, mul_pos zp vp]
  have err : (z - v) * d ^ 4 ≤ 36 := by
    linarith only [mul_le_mul_of_nonneg_right gap (show 0 ≤ d ^ 4 by positivity),
      mul_le_mul dz dv (by positivity) (by norm_num)]
  let q := √(2 * z + z ^ 2)
  have qp : 0 < q := by unfold q; positivity
  have qs : q ^ 2 = 2 * z + z ^ 2 := Real.sq_sqrt (by positivity)
  have zd : z * d ≤ 1 := by
    apply le_of_mul_le_mul_right _ dp
    linarith only [dz, hd]
  have qd : q * d ≤ 5 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num : (0 : ℝ) ≤ 5)).mp
    linarith only [congrArg (· * d ^ 2) qs, dz, pow_le_pow_left₀ (mul_pos zp dp).le zd 2]
  have price : 20 * (q + z) ≤ r := (le_div_iff₀ dp).mpr (by linarith only [zd, qd])
  exact ⟨⟨N,z,√(1 + z ^ 2),q,r,big,zp,by positivity,qp,Real.sq_sqrt (by positivity),
    by linarith only [qs],price,rs,rz⟩, n, vn, err, div_mul_cancel₀ _ dp.ne'⟩

theorem affine (hd : 1000000 ≤ d) (scale : a.t * d ^ 2 = 1)
    (lo : a.t ≤ v) (hi : v ≤ 3 * a.t) (wide : 4 * d ^ 2 ≤ w) {D : ℕ} (hp : 0 < D) :
    Build univ (w * D + v * (D : ℝ) ^ 2 / 2 + 4000 * (d ^ 2 + 2 * a.t * d * D))
      (wall w v D) := by
  obtain ⟨s,ns,vz,err,rs⟩ := tuned hd scale lo hi
  have dp : 0 < d := by linarith only [hd]
  refine join_pieces (by linarith only [hd]) scale (by norm_num) (a.pos.le.trans lo) hp ?_
  intro u n hu _ hn lim
  let m := ⌊u - s.W⌋₊
  have one : 1 ≤ u - s.W := by linarith only [wide, ns, hu, s.WN, s.large]
  have mp : 0 < m := Nat.le_floor (by simpa using one)
  have ml : (m : ℝ) ≤ u - s.W := Nat.floor_le (zero_le_one.trans one)
  have mr : u - s.W < m + 1 := Nat.lt_floor_add_one _
  have left := Build.upright (A := univ) (mem_univ _) mp hn
  have right := free (s.end_cost (w := u - m) (H := n) (by linarith only [ml])
    (by linarith only [mr]) (Nat.cast_nonneg _))
  refine (left.union (right.move m 0)).mono ?_ ?_
  · have pay := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) lim 2)
      (sub_nonneg.mpr vz)
    have fee := mul_le_mul_of_nonneg_right err (sq_nonneg d)
    have price := congrArg (· * d ^ 2) rs
    linarith only [ns, pay, fee, price, mul_le_mul_of_nonneg_left lim s.hr.le, sq_nonneg d]
  rintro x y ⟨x0,x1,y0,y1⟩
  rcases le_total x (m : ℝ) with l | r
  · exact Or.inl ⟨⟨x0,l⟩,y0,y1⟩
  · right
    simp only [Scale.trapezoid,sub_zero]
    exact ⟨sub_nonneg.mpr r, by linarith only [x1, mul_le_mul_of_nonneg_right vz y0], y0, y1⟩

theorem separated (hd : 1000000 ≤ d) (scale : a.t * d ^ 2 = 1)
    {b : ℕ} {T p : ℝ} (hb : 0 < b) (lo : a.t ≤ p) (hi : p ≤ 3 * a.t)
    (room : 4 * d ^ 2 ≤ T - p * b) :
    Build univ (b * T - p * (b : ℝ) ^ 2 / 2 + 4000 * (d ^ 2 + 2 * a.t * d * b))
      (retired b T p) := by
  have h := (swap (affine hd scale lo hi room hb)).halfTurn b T
  refine h.mono (le_of_eq (by ring)) ?_
  rintro x y ⟨x0,x1,y0,y1⟩
  exact ⟨sub_nonneg.mpr y1, by linarith only [y0], sub_nonneg.mpr x1, sub_le_self _ x0⟩

end SquarePacking.SquareCovering.Profile
