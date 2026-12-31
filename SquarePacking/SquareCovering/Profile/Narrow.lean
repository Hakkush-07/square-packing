module

public import SquarePacking.SquareCovering.Profile.Pieces
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finishing a narrow strip with short rectangular covers -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Profile

open Construction


variable {d w H : ℝ}

/-- Choose the old three-angle construction at an auxiliary scale. -/
private theorem auxiliary (hd : 1000000 ≤ d) :
    ∃ s : Scale, (s.N : ℝ) ≤ d ∧ s.z * d ≤ 4 := by
  let b := ⌊√d⌋₊
  have r : 1000 ≤ √d := Real.le_sqrt_of_sq_le (by linarith only [hd])
  have large : 160 ≤ (b : ℝ) := by
    linarith only [r, show √d < b + 1 from Nat.lt_floor_add_one _]
  obtain ⟨s, n, _⟩ := scale_exists large
  have e : (s.N : ℝ) = (b : ℝ) ^ 2 := by rw [n]; push_cast; rfl
  have l : (b : ℝ) ≤ √d := Nat.floor_le (Real.sqrt_nonneg _)
  have u : √d ≤ 2 * b := by
    linarith only [large, show √d < b + 1 from Nat.lt_floor_add_one _]
  have sq := Real.sq_sqrt (show 0 ≤ d by linarith only [hd])
  have le : d ≤ 4 * s.N := by
    linarith only [sq, e, pow_le_pow_left₀ (Real.sqrt_nonneg _) u 2]
  exact ⟨s, by linarith only [e,sq,pow_le_pow_left₀ (Nat.cast_nonneg _) l 2],
    by linarith only [s.zN, mul_le_mul_of_nonneg_left le s.hz.le]⟩

/-- The short side has order `d²` and the long side is at most `d³`.
The grid handles short lengths and very small deficits. -/
theorem rectangle (hd : 1000000 ≤ d) {n : ℕ} (hn : 0 < n) (size : (n : ℝ) ≤ d ^ 3)
    (lo : 500 * d ^ 2 ≤ H) :
    Build univ (H * n + 1000 * d ^ 2) (box H n) := by
  obtain ⟨s, ns, inv⟩ := auxiliary hd
  have dp : 0 < d := by linarith
  have dd : d ≤ d ^ 2 := le_self_pow₀ (by linarith) (by decide)
  have hp : 0 < H := by linarith only [lo, dp, dd]
  let k := ⌈H⌉₊
  let δ := (k : ℝ) - H
  have ck : H ≤ k := Nat.le_ceil _
  have near : δ ≤ 1 := by unfold δ k; linarith only [Nat.ceil_lt_add_one hp.le]
  have small : s.z * n ≤ 4 * d ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left size s.hz.le,
      mul_le_mul_of_nonneg_right inv (sq_nonneg d)]
  have grid (le : δ * n ≤ 100 * d ^ 2) :
      Build univ (H * n + 1000 * d ^ 2) (box H n) := by
    have kp : 0 < k := by exact_mod_cast (hp.trans_le ck)
    refine (Build.upright (A := univ) (mem_univ _) kp hn).mono ?_ ?_
    · unfold δ at le
      linarith only [le, sq_nonneg d]
    · exact fun _ _ p => ⟨⟨p.1.1, p.1.2.trans ck⟩, p.2⟩
  rcases le_or_gt (n : ℝ) (100 * d ^ 2) with short | long
  · exact grid (by linarith only [short, mul_le_mul_of_nonneg_right near (Nat.cast_nonneg n)])
  rcases le_or_gt (2 * s.z) δ with gap | close
  · obtain ⟨m,h,hm,hh,height,b,cost,l,u⟩ := s.choose_height gap
    have cm : (m : ℝ) ≤ 24 * d ^ 2 := by
      linarith only [cost, mul_le_mul_of_nonneg_right near (sq_nonneg (s.N : ℝ)),
        pow_le_pow_left₀ (Nat.cast_nonneg _) ns 2]
    have lt : m < k := by
      exact_mod_cast (show (m : ℝ) < k by linarith only [cm, ck, lo, sq_pos_of_pos dp])
    let G := k - m
    have ge : (G : ℝ) = k - (m : ℝ) := Nat.cast_sub lt.le
    have wide : 2 * s.W + s.z * h + s.β ≤ n := by
      linarith only [s.WN, ns, s.b_two, s.large, long, b, cm, dd,
        mul_le_mul_of_nonneg_right s.z_small hh]
    have base := Build.upright (A := univ) (mem_univ _) hn (Nat.sub_pos_of_lt lt)
    have band := (free (s.band hh hm height wide)).move 0 G
    unfold δ at l u
    have top : H ≤ G + h := by linarith only [ge,l]
    refine (swap (base.union band)).mono ?_ ?_
    · change n * (G : ℝ) + _ ≤ _
      linarith only [mul_le_mul_of_nonneg_left
        (show G + h ≤ H + s.z by linarith only [ge,u]) (Nat.cast_nonneg n),
        small, ns, dd, b, cm, mul_le_mul_of_nonneg_right s.small hh, sq_nonneg d]
    rintro x y ⟨⟨x0,x1⟩,y0,y1⟩
    rcases le_total x (G : ℝ) with a | a
    · exact Or.inl ⟨⟨y0,y1⟩,x0,a⟩
    · right
      simp only [box,sub_zero]
      exact ⟨⟨y0,y1⟩,sub_nonneg.mpr a,by linarith only [x1,top]⟩
  · apply grid
    linarith only [small, mul_le_mul_of_nonneg_right close.le (Nat.cast_nonneg n), sq_nonneg d]

/-- On intervals of length `d³`, replacing the wall of slope at most
`d⁻⁴` by its outer height costs at most `d²` in area. -/
theorem narrow {a : Timing} (hd : 1000000 ≤ d) (scale : a.t * d ^ 2 = 1)
    (lo : 500 * d ^ 2 ≤ w) (hi : w ≤ 1500 * d ^ 2) (hp : 0 < H)
    (size : a.t ^ 2 * H ≤ 41) :
    Build univ (w * H + a.z * H ^ 2 / 2 + 200000 * d ^ 3) (wall w a.z H) := by
  have dp : 0 < d := by linarith
  have ht := a.pos
  have dd : d ^ 2 ≤ d ^ 3 := pow_le_pow_right₀ (by linarith) (by decide)
  let D := ⌈H⌉₊
  have hD : H ≤ D := Nat.le_ceil _
  have dD : (D : ℝ) < H + 1 := Nat.ceil_lt_add_one hp.le
  have pos : 0 < D := by exact_mod_cast hp.trans_le hD
  have fit : a.t ^ 2 * D ≤ 42 := by
    linarith only [size, a.tiny, a.small, mul_le_mul_of_nonneg_left dD.le (sq_nonneg a.t)]
  have cover : Build univ
      (w * D + a.z * (D : ℝ) ^ 2 / 2 + 1100 * (d ^ 2 + 2 * a.t * d * D)) (wall w a.z D) := by
    refine join_pieces (by linarith) scale (by norm_num) a.zp.le pos ?_
    intro u n hu _ hn lim
    have hz := a.zp
    have s : 500 * d ^ 2 ≤ u + a.z * n :=
      lo.trans (hu.trans (le_add_of_nonneg_right (by positivity)))
    refine (rectangle hd hn lim s).mono ?_ ?_
    · have x : a.z * (n : ℝ) ^ 2 ≤ d ^ 2 := by
        have b := mul_le_mul a.upper (pow_le_pow_left₀ (Nat.cast_nonneg n) lim 2)
          (sq_nonneg _) (sq_nonneg _)
        linarith only [b, congrArg (fun y => y ^ 2 * d ^ 2) scale]
      linarith only [x, sq_nonneg d]
    · rintro x y ⟨x0,x1,y0,y1⟩
      exact ⟨⟨x0, by linarith only [x1,mul_le_mul_of_nonneg_left y1 hz.le]⟩, y0, y1⟩
  refine cover.mono ?_ (fun _ _ p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.trans hD⟩)
  have ew := mul_le_mul_of_nonneg_left dD.le
    (show 0 ≤ w by linarith only [lo,sq_nonneg d])
  have ez : a.z * D ≤ 42 := by
    linarith only [fit,mul_le_mul_of_nonneg_right a.upper (Nat.cast_nonneg D)]
  have dd' : 1 ≤ d ^ 3 := one_le_pow₀ (by linarith)
  have dt : a.t * d * D ≤ 42 * d ^ 3 := by
    linarith only [mul_le_mul_of_nonneg_left fit (pow_nonneg dp.le 3),
      congrArg (· * (a.t * d * D)) scale]
  have area := mul_le_mul (show D - H ≤ 1 by linarith only [dD])
    (show a.z * (D + H) ≤ 84 by
      linarith only [ez, mul_le_mul_of_nonneg_left hD a.zp.le])
    (mul_nonneg a.zp.le (by positivity)) zero_le_one
  linarith only [ew,hi,area,dt,dd,dd']

end SquarePacking.SquareCovering.Profile
