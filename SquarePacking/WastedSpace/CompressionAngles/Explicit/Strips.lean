module

public import SquarePacking.WastedSpace.CompressionAngles.Explicit.Block
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two strips with four congruent fillings -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.CompressionAngles.Explicit

open Staircase Set

theorem angle {p c : ℝ} (cp : 0 < c) (unit : c ^ 2 + (p * c) ^ 2 = 1) :
    Real.cos (Real.arctan p) = c ∧ Real.sin (Real.arctan p) = p * c := by
  have eq : 1 / Real.sqrt (1 + p ^ 2) = c := by
    rw [div_eq_iff (by positivity)]
    apply (pow_left_inj₀ (by norm_num) (by positivity) (by decide : 2 ≠ 0)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  rw [Real.cos_arctan, Real.sin_arctan, ← eq, mul_one_div]
  exact ⟨rfl, rfl⟩

structure Strip where
  b : ℕ
  c : ℝ
  z : ℝ
  w : ℝ
  r : ℝ
  cp : 0 < c
  zp : 0 < z
  wp : 0 < w
  rp : 0 ≤ r
  unit : c ^ 2 + (z * c) ^ 2 = 1
  width : w = b * c + z * c

namespace Strip

variable (S : Strip)

def pitch := S.c + S.z * (S.z * S.c)

private theorem rise : 1 ≤ S.pitch := by
  have c := S.cp
  have e : S.pitch * S.c = 1 := by unfold pitch; linarith only [S.unit]
  apply le_of_mul_le_mul_right _ c
  nlinarith only [e, S.unit, sq_nonneg (S.z * S.c), c]

private def tile (i j : ℕ) :=
  tileAt (Real.arctan S.z) (S.z * S.c + i * S.c)
    (S.r + S.z * (S.z * S.c + i * S.c) + j * S.pitch)

private theorem coords {i j : ℕ} {x : Point} (hx : x ∈ (S.tile i j).openTile) :
    ∃ u v : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
      x.1 = (i + u) * S.c + (1-v) * (S.z * S.c) ∧
      x.2 - S.z * x.1 = S.r + (j + v) * S.pitch := by
  obtain ⟨u, v, hu, hu', hv, hv', a, b⟩ := inside_tile hx
  obtain ⟨co, si⟩ := angle S.cp S.unit
  rw [co, si] at a b
  refine ⟨u, v, hu, hu', hv, hv', by linarith,?_⟩
  rw [a, b]
  unfold pitch
  ring

private def body (n : ℕ) := {x : Point | 0 < x.1 ∧ x.1 < S.w ∧
  S.r < x.2 - S.z * x.1 ∧ x.2 - S.z * x.1 < S.r + n * S.pitch}

private theorem rows {A : Set ℝ} (ang : Real.arctan S.z ∈ A) (n : ℕ) :
    Fits A (S.body n) (S.b * (n : ℝ)) := by
  have pp := lt_of_lt_of_le zero_lt_one S.rise
  apply Fits.of_family (fun i : Fin S.b × Fin n => S.tile i.1 i.2)
    (by simp) (fun _ => ang)
  · intro i x hx
    obtain ⟨u, v, hu, hu', hv, hv', a, b⟩ := S.coords hx
    have iu : i.1.val + u < (S.b : ℝ) := by
      linarith [show (i.1.val : ℝ) + 1 ≤ S.b by exact_mod_cast i.1.isLt]
    have jv : i.2.val + v < (n : ℝ) := by
      linarith [show (i.2.val : ℝ) + 1 ≤ n by exact_mod_cast i.2.isLt]
    have sp := mul_pos S.zp S.cp
    exact ⟨by rw [a]; exact add_pos (mul_pos (by positivity) S.cp) (mul_pos (by linarith) sp),
      by linarith only [a, S.width, mul_lt_mul_of_pos_right iu S.cp, mul_pos hv sp],
      by rw [b]; exact lt_add_of_pos_right _ (mul_pos (by positivity) pp),
      by linarith only [b, mul_lt_mul_of_pos_right jv pp]⟩
  · intro i j x hx hy
    obtain ⟨u, v, hu, hu', hv, hv', a, b⟩ := S.coords hx
    obtain ⟨g, h, hg, hg', hh, hh', d, e⟩ := S.coords hy
    have eq := mul_right_cancel₀ pp.ne' (add_left_cancel (b.symm.trans e))
    have je := index_eq hv hv' hh hh' eq
    have vh : v = h := by rw [je] at eq; linarith
    rw [vh] at a
    exact Prod.ext (Fin.ext (index_eq hu hu' hg hg'
      (mul_right_cancel₀ S.cp.ne' (add_right_cancel (a.symm.trans d))))) (Fin.ext je)

theorem band {A : Set ℝ} {ℓ count : ℝ} (n : ℕ) (ang : Real.arctan S.z ∈ A)
    (endFit : Fits A (roof S.w S.r S.z) count)
    (room : 2 * S.r + S.z * S.w + n * S.pitch ≤ ℓ) :
    Fits A (box ℓ S.w) (count + S.b * n + count) := by
  let V := {x ∈ box S.w ℓ | x.2 - S.z * x.1 < S.r + n * S.pitch}
  let T := {x ∈ box S.w ℓ | S.r + n * S.pitch < x.2 - S.z * x.1}
  have nn := mul_nonneg (Nat.cast_nonneg n) (zero_le_one.trans S.rise)
  have sub : roof S.w S.r S.z ⊆ V := by
    rintro x ⟨a, b, c, d⟩
    exact ⟨⟨a, b, c, by linarith [S.rp, mul_lt_mul_of_pos_left b S.zp]⟩, by linarith⟩
  have mid : S.body n ⊆ V := by
    rintro x ⟨a, b, c, d⟩
    exact ⟨⟨a, b, by linarith [S.rp, mul_pos S.zp a],
      by linarith [S.rp, mul_lt_mul_of_pos_left b S.zp]⟩, d⟩
  have top : Fits A T count := by
    refine endFit.halfTurn S.w ℓ ?_
    intro x hx
    obtain ⟨⟨a, b, c, d⟩,_⟩ := sub hx
    simp only [T, box, mem_ofPred_eq]
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith [hx.2.2.2]⟩
  have bot := endFit.add (S.rows ang n) sub mid
    (fun _ a b => by linarith only [a.2.2.2, b.2.2.1])
  have all := bot.add (T := box S.w ℓ) top (fun _ a => a.1) (fun _ b => b.1)
    (fun _ a b => by linarith only [a.2, b.2])
  refine all.turn ℓ 0 ?_
  rintro x ⟨a, b, c, d⟩
  simp only [box, mem_ofPred_eq, zero_add]
  exact ⟨by linarith, by linarith, a, b⟩

theorem square {k m : ℕ} {A : Set ℝ} {cost : ℝ} (zero : 0 ∈ A)
    (ang : Real.arctan S.z ∈ A) (wide : S.b + 2 * m ≤ k) (short : S.w < S.b)
    (room : 2 * S.r + S.z * S.w + (k - 2 * (m : ℝ)) * S.pitch ≤ k - (S.b - S.w))
    (ends : Fits A (roof S.w S.r S.z) (m * (S.b : ℝ) - cost)) :
    ∃ L : ℝ, 0 ≤ L ∧ L < k ∧ Fits A (box L L) ((k : ℝ) ^ 2 - 4 * cost) := by
  let a := k - S.b
  let L := (a : ℝ) + S.w
  have ae : (a : ℝ) = k - (S.b : ℝ) := Nat.cast_sub (by omega)
  have j : ((a - 2 * m : ℕ) : ℝ) = a - 2 * (m : ℝ) := by
    rw [Nat.cast_sub (by unfold a; omega)]
    push_cast
    rfl
  have n : ((k - 2 * m : ℕ) : ℝ) = k - 2 * (m : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have small := S.band (ℓ := a) (a - 2 * m) ang ends (by
    rw [j, ae]; linarith only [room, short, mul_le_mul_of_nonneg_left S.rise (Nat.cast_nonneg S.b)])
  have big := S.band (ℓ := L) (k - 2 * m) ang ends (by rw [n]; unfold L; linarith)
  refine ⟨L, add_nonneg (Nat.cast_nonneg a) S.wp.le, by unfold L; linarith, ?_⟩
  apply (Frame.assemble_square (Fits.grid zero a a) rfl S.wp.le small big).forget.lower
  rw [j, n, ae]
  exact le_of_eq (by ring)

end Strip

end SquarePacking.WastedSpace.CompressionAngles.Explicit
