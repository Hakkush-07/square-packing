module

public import SquarePacking.CubePacking.SideThree.Patch.Oblique.Parameters
public import SquarePacking.CubePacking.SideThree.Transverse.Test

/-! # Interpolation of the quadratic and quartic direction parameters -/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.Transverse

open TwentyTwo
noncomputable section
open Patch.Oblique (cosine sine denom denom_pos)

def V.real (p : V ℤ) : V ℝ := ⟨p.x, p.y, p.z, p.w⟩
def V.times (k : ℝ) (p : V ℝ) : V ℝ := ⟨k * p.x, k * p.y, k * p.z, k * p.w⟩

def Linear (f : V ℝ → ℝ) := ∀ p : V ℝ,
  f p = p.x * f ⟨1, 0, 0, 0⟩ + p.y * f ⟨0, 1, 0, 0⟩ + p.z * f ⟨0, 0, 1, 0⟩ + p.w * f ⟨0, 0, 0, 1⟩

theorem Linear.plus {f : V ℝ → ℝ} (h : Linear f) (p q : V ℝ) :
    f (p.plus q) = f p + f q := by
  rw [h (p.plus q), h p, h q]
  unfold V.plus
  ring

theorem Linear.times {f : V ℝ → ℝ} (h : Linear f) (k : ℝ) (p : V ℝ) :
    f (p.times k) = k * f p := by
  rw [h (p.times k), h p]
  unfold V.times
  ring

@[simp] theorem V.real_plus (p q : V ℤ) : (p.plus q).real = p.real.plus q.real := by
  simp [V.real, V.plus]

@[simp] theorem V.real_product (p q : V ℤ) : (p.product q).real = p.real.product q.real := by
  simp [V.real, V.product]

def unit (x y : ℝ) : V ℝ := ⟨x, y, 0, 1⟩

namespace Range

def Contains (r : Range) (a : ℝ) := (r.lo : ℝ) ≤ scale * a ∧ scale * a ≤ r.hi

variable {r : Range} {a x y : ℝ}

theorem Contains.cut (h : r.Contains a) : r.lower.Contains a ∨ r.upper.Contains a :=
  (le_total ((scale : ℝ)*a) (↑((r.lo+r.hi)/2) : ℝ)).imp (fun e => ⟨h.1,e⟩) (fun e => ⟨e,h.2⟩)

private def blend (p q t : V ℝ) (u v : ℝ) :=
  ((p.times (u ^ 2)).plus (q.times (u * v))).plus (t.times (v ^ 2))

private theorem interpolate (h : r.Contains a) (hx : cosine a = x * denom a)
    (hy : sine a = y * denom a) :
    ∃ u v m : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 < m ∧
      blend (r.quad 0).real (r.quad 1).real (r.quad 2).real u v = (unit x y).times m := by
  have hp : (0 : ℝ) < scale := by norm_num [scale]
  obtain ⟨u, v, hu, hv, hs, he⟩ : ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 < u + v ∧
      u * r.lo + v * r.hi = scale * a * (u + v) := by
    rcases lt_or_eq_of_le (h.1.trans h.2) with e | e
    · refine ⟨r.hi - scale * a, scale * a - r.lo, sub_nonneg.mpr h.2, sub_nonneg.mpr h.1,
        by linarith only [e], ?_⟩
      ring
    · exact ⟨1, 0, by norm_num, le_rfl, by norm_num, by linarith only [h.1, h.2, e]⟩
  refine ⟨u, v, (scale : ℝ) ^ 2 * (u + v) ^ 2 * denom a, hu, hv,
    mul_pos (mul_pos (sq_pos_of_pos hp) (sq_pos_of_pos hs)) (denom_pos _), ?_⟩
  unfold blend
  simp only [quad, polar, V.real, V.plus, V.times, unit, Int.cast_add, Int.cast_sub, Int.cast_pow,
    Int.cast_mul, Int.cast_zero, V.mk.injEq]
  have h₂ := congrArg (fun e : ℝ => e ^ 2) he
  unfold cosine denom at hx
  unfold sine denom at hy
  unfold denom
  refine ⟨?_, ?_, by ring, ?_⟩
  · linear_combination -h₂ + (scale : ℝ) ^ 2 * (u + v) ^ 2 * hx
  · linear_combination 2 * (scale : ℝ) * (u + v) * he + (scale : ℝ) ^ 2 * (u + v) ^ 2 * hy
  · linear_combination h₂

theorem quad_nonpos (h : r.Contains a) (hx : cosine a = x * denom a)
    (hy : sine a = y * denom a) {f : V ℝ → ℝ} (hf : Linear f)
    (hn : ∀ i, f (r.quad i).real ≤ 0) : f (unit x y) ≤ 0 := by
  obtain ⟨u, v, m, hu, hv, hm, he⟩ := interpolate h hx hy
  apply nonpos_of_mul_nonpos_right _ hm
  rw [← hf.times, ← he, blend, hf.plus, hf.plus, hf.times, hf.times, hf.times]
  exact add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hn 0))
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hu hv) (hn 1)))
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hn 2))

private theorem product_blend (p q r : V ℝ) (u v : ℝ) :
    (blend p q r u v).product (blend p q r u v) =
    (((((p.product p).times (u ^ 4)).plus
      (((p.product q).plus (q.product p)).times (u ^ 3 * v))).plus
      ((((p.product r).plus (q.product q)).plus (r.product p)).times (u ^ 2 * v ^ 2))).plus
      (((q.product r).plus (r.product q)).times (u*v^3))).plus ((r.product r).times (v^4)) := by
  simp only [blend, V.plus, V.product, V.times, V.mk.injEq]
  constructor <;> [ring; constructor <;> [ring; constructor <;> ring]]

theorem quart_nonpos (h : r.Contains a) (hx : cosine a = x * denom a)
    (hy : sine a = y * denom a) {f : V ℝ → ℝ} (hf : Linear f)
    (hn : ∀ i, f (r.quart i).real ≤ 0) : f ⟨x, y, x * y, 1⟩ ≤ 0 := by
  obtain ⟨u, v, m, hu, hv, hm, he⟩ := interpolate h hx hy
  have eq : (V.times m (unit x y)).product (V.times m (unit x y)) =
      V.times (m ^ 2) ⟨x, y, x * y, 1⟩ := by
    simp only [unit, V.times, V.product, V.mk.injEq]
    constructor <;> [ring; constructor <;> [ring; constructor <;> ring]]
  apply nonpos_of_mul_nonpos_right _ (sq_pos_of_pos hm)
  rw [← hf.times, ← eq, ← he, product_blend]
  simp only [hf.plus, hf.times]
  have hn' (i : Fin 5) (d : ℝ) (hd : 0 ≤ d) := mul_nonpos_of_nonneg_of_nonpos hd (hn i)
  have t := add_nonpos (add_nonpos (add_nonpos (add_nonpos
    (hn' 0 (u ^ 4) (by positivity)) (hn' 1 (u ^ 3 * v) (by positivity)))
    (hn' 2 (u ^ 2 * v ^ 2) (by positivity))) (hn' 3 (u * v ^ 3) (by positivity)))
    (hn' 4 (v ^ 4) (by positivity))
  simpa only [quart, V.real_plus, V.real_product, hf.plus] using t

end Range
end

end SquarePacking.CubePacking.Seventeen.Transverse
