module

public import SquarePacking.SquareCovering.Sharp.Anchor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Joining slabs without repeated rounding losses -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Sharp

open Construction Profile

variable {a : Timing} {u w H : ℝ} {m : ℕ}

theorem slab (h : Scale a u) (wide : 20 ≤ a.t ^ 2 * w) (tall : 100 ≤ a.t ^ 2 * H)
    (bound : a.t ^ 3 * H ≤ u⁻¹) (ce : H ≤ m) :
    Build univ (w * H + a.z * H ^ 2 / 2 + (2 + 10000000 * u⁻¹) * a.t * H +
      20000000 * u ^ 6 + w * (m - H)) (wall w a.z H) := by
  have ht := a.pos
  have hu := h.up
  have hp : 0 < H := pos_of_mul_pos_right (by linarith only [tall] : 0 < a.t ^ 2 * H)
    (sq_nonneg _)
  obtain ⟨s,j,S,r,jp,jw,se,su,we,te,qe⟩ := anchor h wide tall bound
  have sp : 0 < S := pos_of_mul_pos_right (by linarith only [se] : 0 < a.t ^ 2 * S)
    (sq_nonneg _)
  obtain ⟨w0,w1⟩ := r.bounds h
  have base := Build.upright (A := univ) (mem_univ _) jp
    (show 0 < m by exact_mod_cast hp.trans_le ce)
  have bot := start_interval h.large_sq h.tilt_sq s.sizes.1 s.sizes.2.1 w0 w1 se su
  refine (base.union ((bot.union (run h r)).move j S)).mono ?_ ?_
  · have cost : a.t * ((s.N : ℝ) ^ 2 - width s ^ 2) ≤ 96 * u ^ 6 := by
      have span : a.t * s.N ≤ 12 * u ^ 4 := by
        apply le_of_mul_le_mul_left _ ht
        linarith only [s.sizes.2.1, h.tilt]
      have sq := pow_le_pow_left₀ (show (0 : ℝ) ≤ s.N - 4 by linarith only [s.sizes.2.2]) w0 2
      linarith only [mul_le_mul_of_nonneg_left sq ht.le, ht, span,
        show u ^ 4 ≤ u ^ 6 from pow_le_pow_right₀ h.one (by decide)]
    unfold target area
    rw [we,te,qe]
    rw [we] at cost
    linarith only [cost, mul_le_mul_of_nonneg_right jw (sub_nonneg.mpr ce),
      show 0 ≤ (2 + 10000000 * u⁻¹) * a.t * S by positivity, pow_pos hu 6]
  rintro x y ⟨x0,x1,y0,y1⟩
  rcases le_total x (j : ℝ) with l | r
  · exact Or.inl ⟨⟨x0,l⟩,y0,y1.trans ce⟩
  have edge : x - j ≤ width s + a.z * (y - S) := by linarith only [we,x1]
  rcases le_total (y - S) (a.t * (x - j)) with b | c
  · exact Or.inr (Or.inl ⟨sub_nonneg.mpr r,edge,by linarith only [y0],b⟩)
  · exact Or.inr (Or.inr ⟨sub_nonneg.mpr r,edge,by linarith only [te,y1],qe.symm ▸ c⟩)

theorem Scale.limit (h : Scale a u) (le : H ≤ u ^ 11) : a.t ^ 3 * H ≤ u⁻¹ := by
  apply le_of_mul_le_mul_left _ h.up
  linarith only [mul_le_mul_of_nonneg_left le (mul_nonneg h.up.le (pow_nonneg a.pos.le 3)),
    congrArg (· ^ 3) h.tilt, h.inv]

/-- Split at integer heights. The cost of each extra pair of caps
is absorbed by the lower order term on that slab. -/
theorem end_cover (h : Scale a u) (wide : 20 ≤ a.t ^ 2 * w) (tall : 100 ≤ a.t ^ 2 * H)
    (ce : H ≤ m) :
    Build univ (w * H + a.z * H ^ 2 / 2 + (2 + 100000000 * u⁻¹) * a.t * H +
      20000000 * u ^ 6 + (w + a.z * H) * (m - H)) (wall w a.z H) := by
  have hu := h.up
  have ht := a.pos
  have hz := a.zp
  induction m using Nat.strong_induction_on generalizing w H with
  | ind m ih =>
    have hp : 0 < H := pos_of_mul_pos_right (by linarith only [tall] : 0 < a.t ^ 2 * H)
      (sq_nonneg _)
    rcases le_or_gt H (u ^ 11) with stop | long
    · refine (slab h wide tall (h.limit stop) ce).mono ?_ (fun _ _ p => p)
      linarith only [mul_nonneg (mul_pos hz hp).le (sub_nonneg.mpr ce),
        show 0 ≤ u⁻¹ * a.t * H by positivity]
    let B := ⌊u ^ 11 / 2⌋₊
    have lo : u ^ 11 / 2 < B + 1 := Nat.lt_floor_add_one _
    have hi : (B : ℝ) ≤ u ^ 11 / 2 := Nat.floor_le (by positivity)
    have big : 1000000 * u ^ 8 ≤ u ^ 11 := by
      linarith only [mul_le_mul_of_nonneg_right (h.large.trans
        (show u ≤ u ^ 3 from le_self_pow₀ h.one (by decide))) (pow_nonneg hu.le 8)]
    have cost : u ^ 11 ≤ 3 * B := by
      linarith only [lo,big,one_le_pow₀ (n := 8) h.one]
    have high : 100 ≤ a.t ^ 2 * B := by
      linarith only [mul_le_mul_of_nonneg_left big (sq_nonneg a.t),h.square,
        mul_le_mul_of_nonneg_left cost (sq_nonneg a.t)]
    have le : (B : ℝ) ≤ H - B := by linarith only [long,hi]
    have bm : B ≤ m := by exact_mod_cast (show (B : ℝ) ≤ m by linarith only [ce,hi,long])
    have bp : 0 < B := by exact_mod_cast (show (0 : ℝ) < B by linarith only [cost,pow_pos hu 11])
    have eq : ((m - B : ℕ) : ℝ) = m - B := Nat.cast_sub bm
    have more : 20 ≤ a.t ^ 2 * (w + a.z * B) := by
      linarith only [wide, mul_nonneg (mul_nonneg (sq_nonneg a.t) hz.le) (Nat.cast_nonneg B)]
    have top := ih (m - B) (by omega) more
      (high.trans (mul_le_mul_of_nonneg_left le (sq_nonneg a.t)))
      (by linarith only [eq,ce])
    have bottom := slab h wide high (h.limit (by linarith only [hi,pow_pos hu 11]))
      (le_refl (B : ℝ))
    refine (bottom.union (top.move 0 B)).mono ?_ ?_
    · have pay : u ^ 6 ≤ 3 * u⁻¹ * a.t * B := by
        apply le_of_mul_le_mul_left _ hu
        linarith only [congrArg (· * u ^ 7) h.tilt, congrArg (· * (a.t * B)) h.inv,
          mul_le_mul_of_nonneg_left cost ht.le]
      rw [eq]
      linarith only [pay, pow_pos hu 6]
    rintro x y ⟨x0,x1,y0,y1⟩
    rcases le_total y (B : ℝ) with p | p
    · exact Or.inl ⟨x0,x1,y0,p⟩
    right
    simp only [wall, sub_zero]
    exact ⟨x0,by linarith only [x1],sub_nonneg.mpr p,by linarith only [y1]⟩

end SquarePacking.SquareCovering.Sharp
