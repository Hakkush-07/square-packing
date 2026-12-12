module

public import SquarePacking.CubePacking.CubicWaste.Motions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Choosing the slope and the change of rows

Write h for the square root of the height scale. The two integer counts m and k
share a single strip of width m+t, where t is the tangent of the tilt. -/

@[expose] public section
noncomputable section

open Finset

namespace SquarePacking.HypercubePacking.CubicWaste

structure Tilt (h : ℝ) (m : ℕ) where
  c : ℝ
  s : ℝ
  t : ℝ
  k : ℕ
  unit : c ^ 2 + s ^ 2 = 1
  cp : 0 < c
  sn : 0 ≤ s
  tn : 0 ≤ t
  tangent : c * t = s
  count : c * (m + t) = k
  low : 2 ≤ (1 - c) * h ^ 2
  high : (1 - c) * h ^ 2 ≤ 3
  small : t * h ≤ 4
  scale : 10 ≤ h
  long : 10 * h ^ 2 ≤ m

namespace Tilt

variable {h : ℝ} {m : ℕ}

theorem exists_tilt (hh : 10 ≤ h) (hm : 10 * h ^ 2 ≤ m) : Nonempty (Tilt h m) := by
  have hp : 0 < h := by linarith
  have h2 : 100 ≤ h ^ 2 := by nlinarith
  have hp2 : 0 < h ^ 2 := by positivity
  let a := 2 / h ^ 2
  let b := 3 / h ^ 2
  let n := ⌈(m : ℝ) * a⌉₊
  let f (q : ℝ) := (m : ℝ) * q - Real.sqrt (2 * q - q ^ 2)
  have hab : a ≤ b := by unfold a b; gcongr; norm_num
  have ha : 0 < a := by unfold a; positivity
  have hb : b ≤ 1 / 10 := (div_le_iff₀ hp2).mpr (by linarith)
  have hm' : (m : ℝ) * a + 2 ≤ (m : ℝ) * b := by
    unfold a b
    field_simp
    linarith
  have hn : (n : ℝ) < (m : ℝ) * a + 1 := Nat.ceil_lt_add_one (by positivity)
  have hu : Real.sqrt (2 * b - b ^ 2) ≤ 1 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num, by nlinarith [sq_nonneg (1 - b)]⟩
  have hf : (n : ℝ) ∈ Set.Icc (f a) (f b) :=
    ⟨(sub_le_self _ (Real.sqrt_nonneg _)).trans (Nat.le_ceil _), by unfold f; linarith⟩
  obtain ⟨q, ⟨hqa, hqb⟩, he⟩ :=
    intermediate_value_Icc hab (show ContinuousOn f _ by unfold f; fun_prop) hf
  let s := Real.sqrt (2 * q - q ^ 2)
  let c := 1 - q
  have hq : 0 < q := ha.trans_le hqa
  have hq' := hqb.trans hb
  have hc : 0.9 ≤ c := by dsimp [c]; linarith
  have hcp : 0 < c := by linarith
  have hs := Real.sq_sqrt (show 0 ≤ 2 * q - q ^ 2 by nlinarith)
  change s ^ 2 = _ at hs
  have hsn : 0 ≤ s := Real.sqrt_nonneg _
  have hhi : q * h ^ 2 ≤ 3 := (le_div_iff₀ hp2).mp hqb
  have hlo : 2 ≤ q * h ^ 2 := (div_le_iff₀ hp2).mp hqa
  have hsmall : s * h ≤ 3 := by
    nlinarith only [hhi, mul_le_mul_of_nonneg_right (show s ^ 2 ≤ 2 * q by
      linarith only [hs, sq_nonneg q]) hp2.le, sq_nonneg (s * h - 3)]
  have hnm : n ≤ m := by
    have h : (n : ℝ) ≤ m := by
      linarith only [hm', hn, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) m),
        Nat.cast_nonneg (α := ℝ) m]
    exact_mod_cast h
  refine ⟨⟨c, s, s / c, m - n, ?_, hcp, hsn, by positivity, ?_, ?_, ?_, ?_, ?_, hh, hm⟩⟩
  · unfold c; linarith only [hs]
  · field_simp
  · rw [mul_add, mul_div_cancel₀ _ hcp.ne', Nat.cast_sub hnm]
    change (m : ℝ) * q - s = (n : ℝ) at he
    unfold c
    linarith only [he]
  · unfold c; linarith
  · unfold c; linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ hcp]; linarith

def W (A : Tilt h m) : ℝ := m + A.t

variable (A : Tilt h m)

include A in
theorem hp : 0 < h := by linarith [A.scale]
theorem Wn : 0 ≤ A.W := add_nonneg (Nat.cast_nonneg _) A.tn

theorem trig : A.c + A.s * A.t = 1 / A.c := by
  rw [eq_div_iff A.cp.ne']
  calc
    _ = A.c ^ 2 + A.s * (A.c * A.t) := by ring
    _ = _ := by rw [A.tangent, ← sq, A.unit]

theorem sin_small : A.s * h ≤ 4 := by
  have hc : A.c ≤ 1 := by nlinarith only [A.unit, sq_nonneg A.s]
  have hs : A.s ≤ A.t := A.tangent.symm.le.trans (mul_le_of_le_one_left A.tn hc)
  exact (mul_le_mul_of_nonneg_right hs A.hp.le).trans A.small

/-- Keep J rows horizontal and make the remaining K rows run along the tilted axis. -/
theorem rows {g : ℝ} (hg : h ^ 2 ≤ g) (hg' : g ≤ 2 * h ^ 2) :
    ∃ J K : ℕ, J + A.s + K * A.c ≤ g ∧
      A.W * g - A.W * (10 / h) ≤ (J : ℝ) * m + K * A.k := by
  let M := ⌈g⌉₊
  let q := 1 - A.c
  have hh := A.scale
  have hp := A.hp
  have hpos : 0 < q := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) A.low) (sq_nonneg h)
  have hm : g ≤ M := Nat.le_ceil _
  have hm' : (M : ℝ) < g + 1 := Nat.ceil_lt_add_one (by nlinarith)
  have hmq : 2 ≤ (M : ℝ) * q := by
    have h := mul_le_mul_of_nonneg_right (hg.trans hm) hpos.le
    unfold q at *
    linarith only [h, A.low]
  have hs : A.s ≤ 1 := by nlinarith only [A.unit, sq_nonneg A.c]
  let J := ⌊(g - M * A.c - A.s) / q⌋₊
  have hnum : 0 ≤ g - M * A.c - A.s := by unfold q at hmq; linarith
  have hj : (J : ℝ) * q ≤ g - M * A.c - A.s :=
    (le_div_iff₀ hpos).mp (Nat.floor_le (div_nonneg hnum hpos.le))
  have hj' : g - M * A.c - A.s < ((J : ℝ) + 1) * q :=
    (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one _)
  have hjm : J ≤ M := by
    have h : (J : ℝ) ≤ M := by
      apply (mul_le_mul_iff_left₀ hpos).mp
      unfold q at *
      linarith only [hj, hm, A.sn]
    exact_mod_cast h
  refine ⟨J, M - J, ?_, ?_⟩
  · rw [Nat.cast_sub hjm]; unfold q at hj; linarith
  rw [Nat.cast_sub hjm, ← A.count]
  have hjh : (J : ℝ) ≤ 3 * h ^ 2 := by
    have hjm' : (J : ℝ) ≤ M := by exact_mod_cast hjm
    nlinarith
  have h1 : ((J : ℝ) * A.t) * h ≤ 2 * A.W := by
    have hu := mul_le_mul_of_nonneg_left A.small (Nat.cast_nonneg (α := ℝ) J)
    unfold W
    linarith only [hu, hjh, A.long, A.tn, sq_nonneg (h : ℝ)]
  have h2 : q * h ≤ 1 := by
    apply (mul_le_mul_iff_left₀ hp).mp
    unfold q
    linarith only [A.high, hh]
  have h3 : (g - J - (M - (J : ℝ)) * A.c) * h ≤ 5 := by
    have h := mul_le_mul_of_nonneg_right hj'.le hp.le
    unfold q at h h2
    linarith only [h, h2, A.sin_small]
  have h4 := mul_le_mul_of_nonneg_left h3 A.Wn
  rw [← mul_div_assoc]
  have h5 : (J : ℝ) * A.t + A.W * (g - J - (M - (J : ℝ)) * A.c) ≤ A.W * 10 / h := by
    apply (le_div_iff₀ hp).mpr
    linarith only [h1, h4, A.Wn]
  unfold W at *
  linarith only [h5]

end Tilt

end SquarePacking.HypercubePacking.CubicWaste
