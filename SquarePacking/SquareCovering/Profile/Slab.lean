module

public import SquarePacking.SquareCovering.Profile.Finish
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A full trapezoidal end, including both boundary cuts -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Profile

open Construction

variable {a : Timing} {d w H : ℝ}

/-- The first column index and row length are chosen together. The
gain from replacing tilted tiles by upright ones tunes the initial slack. -/
theorem anchor {S : ℝ} (se : a.t ^ 2 * S = 10) (wide : 20 ≤ a.t ^ 2 * w)
    (tall : 100 ≤ a.t ^ 2 * H) (bound : a.t ^ 3 * H ≤ 1 / 1000) :
    ∃ (s : State a) (j : ℕ), 0 < j ∧ (j : ℝ) ≤ w ∧
      s.W = w + a.z * S - j ∧ s.T = H - S ∧ s.q = a.t := by
  have ht := a.pos
  have hz := a.zp
  have ps := sq_pos_of_pos ht
  have sp : 0 < S := pos_of_mul_pos_right (by linarith only [se] : 0 < a.t ^ 2 * S) ps.le
  have wp : 0 < w := pos_of_mul_pos_right (by linarith only [wide] : 0 < a.t ^ 2 * w) ps.le
  have zs : a.z * S ≤ 10 := by linarith only [se,mul_le_mul_of_nonneg_right a.upper sp.le]
  let P := ⌈w + a.z * S⌉₊ + 2
  let E := (P : ℝ) - w - a.z * S - 1000 * a.t
  have el : 19 / 10 ≤ E := by
    unfold E P
    push_cast
    linarith only [Nat.le_ceil (w + a.z * S),a.small]
  have eu : E ≤ 3 := by
    unfold E P
    push_cast
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ w + a.z * S by positivity),ht]
  have qh : a.t ≤ 2 * a.t := by linarith only [ht]
  have gp := a.gain_pos le_rfl qh
  have h := (a.gains le_rfl qh).2.1
  let N := ⌊E / gain a.t⌋₊
  have u : N * gain a.t ≤ E := (le_div_iff₀ gp).mp
    (Nat.floor_le (div_nonneg (by linarith only [el]) gp.le))
  have v : E < (N + 1 : ℝ) * gain a.t := (div_lt_iff₀ gp).mp (Nat.lt_floor_add_one _)
  have low : 1 - gain a.t < N * gain a.t := by linarith only [v,el]
  have high := u.trans eu
  have sz := a.sizes le_rfl qh low.le high
  have pn : N < P := by
    have nw : (N : ℝ) < w := by
      apply lt_of_mul_lt_mul_left _ ps.le
      linarith only [sz.2.1,wide]
    unfold E at el
    exact_mod_cast (show (N : ℝ) < P by linarith only [nw,el,ht,mul_pos hz sp])
  let j := P - N
  have je : (j : ℝ) = P - (N : ℝ) := Nat.cast_sub pn.le
  have jw : (j : ℝ) ≤ w := by
    unfold E at eu
    linarith only [eu,je,sz.2.2,zs,a.small]
  let W := w + a.z * S - j
  let T := H - S
  have top : 29 ≤ a.t ^ 2 * T := by unfold T; linarith only [tall,se]
  have tp : 0 < T := pos_of_mul_pos_right (by linarith only [top] : 0 < a.t ^ 2 * T) ps.le
  have tiny : a.t ^ 3 * T ≤ 1 / 1000 := by
    unfold T
    linarith only [bound,mul_pos (pow_pos ht 3) sp]
  have slope : a.t + 20 * a.t ^ 4 * T ≤ 2 * a.t := by
    linarith only [mul_le_mul_of_nonneg_left tiny ht.le,ht]
  have reserve : a.t ^ 2 * a.z * T ≤ a.t / 1000 := by
    linarith only [mul_le_mul_of_nonneg_left tiny ht.le,
      mul_le_mul_of_nonneg_right a.upper (mul_nonneg ps.le tp.le)]
  have price : a.z * N ≤ 12 :=
    (mul_le_mul_of_nonneg_right a.upper (Nat.cast_nonneg _)).trans sz.2.1
  have cost : a.t * a.z * (T * a.z) ≤ a.t := by
    have aux := mul_le_mul_of_nonneg_right a.upper (mul_pos hz tp).le
    linarith only [mul_le_mul_of_nonneg_left aux ht.le,
      mul_le_mul_of_nonneg_left reserve ht.le,a.tiny,ht]
  have left : 500 * a.t + 3 * a.t * a.z * (N + 4 * T * a.z) ≤ N - N * gain a.t - W := by
    unfold W
    unfold E at u
    linarith only [je,u,cost,mul_le_mul_of_nonneg_left price ht.le,ht]
  have right : N - N * gain a.t - W + 100 * a.t ^ 2 * a.z * T ≤ 1500 * a.t := by
    unfold W
    unfold E at v
    linarith only [je,v,reserve,h,a.tiny,ht]
  exact ⟨⟨W,T,a.t,N,top,le_rfl,slope,low,high,left,right⟩, j,
    Nat.sub_pos_of_lt pn,jw,rfl,rfl,rfl⟩

/-- The only nonintegral height penalty comes from the initial grid.
No other piece has to round the full width of the end. -/
theorem slab (hd : 1000000 ≤ d) (scale : a.t * d ^ 2 = 1)
    (wide : 20 ≤ a.t ^ 2 * w) (tall : 100 ≤ a.t ^ 2 * H)
    (bound : a.t ^ 3 * H ≤ 1 / 1000) {m : ℕ} (ce : H ≤ m) :
    Build univ (w * H + a.z * H ^ 2 / 2 + 100000000000 * (a.t * H + d ^ 3) +
      w * (m - H)) (wall w a.z H) := by
  have ht := a.pos
  have dp : 0 < d := by linarith
  have hp : 0 < H := pos_of_mul_pos_right (by linarith only [tall] : 0 < a.t ^ 2 * H)
    (sq_nonneg _)
  let S := 10 / a.t ^ 2
  have se : a.t ^ 2 * S = 10 := mul_div_cancel₀ _ (by positivity)
  have sp : 0 < S := by unfold S; positivity
  obtain ⟨s,j,jp,jw,we,te,qe⟩ := anchor se wide tall bound
  have base := Build.upright (A := univ) (mem_univ _) jp
    (show 0 < m by exact_mod_cast hp.trans_le ce)
  have bot := start hd scale s.sizes.1 s.sizes.2.1 s.width.1 s.width.2 se
  have cap := s.run (finish hd scale)
  refine (base.union ((bot.union cap).move j S)).mono ?_ ?_
  · have cost : a.t * d * s.N ≤ 12 * d ^ 3 := by
      linarith only [mul_le_mul_of_nonneg_right (span scale s.sizes.2.1) dp.le]
    unfold State.target balance
    rw [we,te,qe]
    linarith only [cost,mul_le_mul_of_nonneg_right jw (sub_nonneg.mpr ce),
      mul_pos ht sp,mul_pos ht hp,pow_pos dp 3]
  rintro x y ⟨x0,x1,y0,y1⟩
  rcases le_total x (j : ℝ) with l | r
  · exact Or.inl ⟨⟨x0,l⟩,y0,y1.trans ce⟩
  have edge : x - j ≤ s.W + a.z * (y - S) := by linarith only [we,x1]
  rcases le_total (y - S) (a.t * (x - j)) with b | c
  · exact Or.inr (Or.inl ⟨sub_nonneg.mpr r,edge,by linarith only [y0],b⟩)
  · exact Or.inr (Or.inr ⟨sub_nonneg.mpr r,edge,by linarith only [te,y1],qe.symm ▸ c⟩)

end SquarePacking.SquareCovering.Profile
