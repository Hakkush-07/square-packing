/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
-/
module

public import CenteredMaximal.Statement

/-!
# An integer model of a periodic density

A block gives every unit cell of an integer rectangle the same mass. Blocks are added,
so no disjointness hypothesis on the input data is necessary. A periodic primitive
evaluates the mass of a rectangle by telescoping, independently of its physical size.
-/

@[expose] public section

open Finset

namespace CenteredMaximal.Recursive

structure Block where
  l : ℤ
  r : ℤ
  b : ℤ
  t : ℤ
  m : ℤ
  deriving Repr

def Block.Valid (p : Block) (w h : ℤ) : Prop :=
  0 ≤ p.l ∧ p.l ≤ p.r ∧ p.r ≤ w ∧ 0 ≤ p.b ∧ p.b ≤ p.t ∧ p.t ≤ h ∧ 0 ≤ p.m

instance (p : Block) (w h : ℤ) : Decidable (p.Valid w h) := by
  unfold Block.Valid
  infer_instance

def valid (w h : ℤ) (ps : List Block) : Bool :=
  ps.all fun p ↦ decide (p.Valid w h)

def box (l r b t : ℤ) : Finset (ℤ × ℤ) :=
  Ico l r ×ˢ Ico b t

@[simp] theorem mem_box {l r b t : ℤ} {i : ℤ × ℤ} :
    i ∈ box l r b t ↔ (l ≤ i.1 ∧ i.1 < r) ∧ b ≤ i.2 ∧ i.2 < t := by
  simp [box]

def step (w a b x : ℤ) : ℤ :=
  if a ≤ x % w ∧ x % w < b then 1 else 0

def prim (w a b x : ℤ) : ℤ :=
  x / w * (b - a) + min (b - a) (max 0 (x % w - a))

def spanMass (w a b l r : ℤ) : ℤ := prim w a b r - prim w a b l

theorem prim_step {w a b : ℤ} (hw : 0 < w) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ w) (x : ℤ) :
    prim w a b (x + 1) - prim w a b x = step w a b x := by
  have h := Int.emod_add_mul_ediv x w
  have h₀ := Int.emod_nonneg x hw.ne'
  have h₁ := Int.emod_lt_of_pos x hw
  unfold prim step
  by_cases hx : x % w + 1 < w
  · obtain ⟨e, f⟩ := (Int.ediv_emod_unique (a := x + 1) (r := x % w + 1)
        (q := x / w) hw).mpr (by omega)
    rw [e, f]
    split <;> omega
  · obtain ⟨e, f⟩ := (Int.ediv_emod_unique (a := x + 1) (r := 0)
        (q := x / w + 1) hw).mpr (by rw [mul_add, mul_one]; omega)
    rw [e, f, add_mul, one_mul]
    split <;> omega

theorem sum_step {w a b l r : ℤ} (hw : 0 < w) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ w) (hlr : l ≤ r) :
    ∑ x ∈ Ico l r, step w a b x = spanMass w a b l r := by
  induction r, hlr using Int.leInduction with
  | base => simp [spanMass]
  | succ r hr ih =>
    have he : Ico l (r + 1) = insert r (Ico l r) := by
      ext x
      simp only [mem_Ico, mem_insert]
      omega
    rw [he, sum_insert (by simp), ih, ← prim_step hw ha hab hb]
    unfold spanMass
    omega

def mass (w h : ℤ) (ps : List Block) (i : ℤ × ℤ) : ℤ :=
  (ps.map fun p ↦ p.m * step w p.l p.r i.1 * step h p.b p.t i.2).sum

def score (w h : ℤ) (ps : List Block) (l r b t : ℤ) : ℤ :=
  (ps.map fun p ↦ p.m * spanMass w p.l p.r l r * spanMass h p.b p.t b t).sum

def cost (ps : List Block) : ℤ :=
  (ps.map fun p ↦ p.m * (p.r - p.l) * (p.t - p.b)).sum

variable {w h : ℤ} {ps : List Block}

theorem mass_nonneg (hv : valid w h ps) (i : ℤ × ℤ) : 0 ≤ mass w h ps i := by
  induction ps with
  | nil => simp [mass]
  | cons p ps ih =>
    simp only [valid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    have hp := hv.1.2.2.2.2.2.2
    have hs : ∀ k a b x, 0 ≤ step k a b x := by
      intros
      unfold step
      split <;> simp
    change 0 ≤ p.m * step w p.l p.r i.1 * step h p.b p.t i.2 + mass w h ps i
    exact add_nonneg (mul_nonneg (mul_nonneg hp (hs ..)) (hs ..)) (ih hv.2)

theorem mass_sum (hw : 0 < w) (hh : 0 < h) (hv : valid w h ps)
    {l r b t : ℤ} (hl : l ≤ r) (hb : b ≤ t) :
    ∑ i ∈ box l r b t, mass w h ps i = score w h ps l r b t := by
  induction ps with
  | nil => simp [mass, score]
  | cons p ps ih =>
    simp only [valid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨hal, har, hwr, hab, hat, hht, _⟩ := hv.1
    simp only [mass, score, List.map_cons, List.sum_cons, sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ (ih hv.2)
    rw [box, sum_product]
    simp_rw [← mul_sum, sum_step hh hab hat hht hb]
    rw [← sum_mul, ← mul_sum, sum_step hw hal har hwr hl]

theorem span_shift (hw : 0 < w) (a b l r x : ℤ) :
    spanMass w a b (l + x * w) (r + x * w) = spanMass w a b l r := by
  simp only [spanMass, prim, Int.add_mul_ediv_right _ _ hw.ne',
    Int.add_mul_emod_self_right]
  ring

theorem score_shift (hw : 0 < w) (hh : 0 < h) (ps : List Block) (l r b t x y : ℤ) :
    score w h ps (l + x*w) (r + x*w) (b + y*h) (t + y*h) = score w h ps l r b t := by
  simp only [score, span_shift hw, span_shift hh]

theorem mass_mod (w h : ℤ) (ps : List Block) (x y : ℤ) :
    mass w h ps (x % w, y % h) = mass w h ps (x, y) := by
  simp [mass, step]

theorem score_mult (hw : 0 < w) (hh : 0 < h) (ps : List Block) (a b : ℤ) :
    score w h ps 0 (a*w) 0 (b*h) = a * b * cost ps := by
  have hz {k : ℤ} (hk : 0 < k) (l r c : ℤ) :
      spanMass k l r 0 (c*k) = c * (r-l) := by
    simp [spanMass, prim, Int.mul_ediv_cancel _ hk.ne']
  induction ps with
  | nil => simp [score, cost]
  | cons p ps ih =>
    simp only [score, cost, List.map_cons, List.sum_cons, hz hw, hz hh] at ih ⊢
    rw [ih]
    ring

end CenteredMaximal.Recursive
