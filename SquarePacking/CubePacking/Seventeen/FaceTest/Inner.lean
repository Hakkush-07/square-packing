module

public import SquarePacking.CubePacking.Seventeen.Transverse.Chord

/-! # The small-centre inequalities for a face tile -/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.FaceTest

open TwentyTwo Transverse

noncomputable section
open Nineteen Patch

namespace Inner
structure Range3 where
  a : ℤ
  b : ℤ

def Range3.left (x : Range3) : Range3 := ⟨x.a,(x.a+x.b)/2⟩
def Range3.right (x : Range3) : Range3 := ⟨(x.a+x.b)/2,x.b⟩

def done (x y z : Range3) : Bool :=
  let T := x.b ^ 2 + y.b ^ 2 + z.b ^ 2
  decide (x.b < y.a ∨ x.b < z.a ∨ T ≤ 100000*y.a ∨ T ≤ 100000*z.a ∨
    T ≤ 100000*(x.a+z.a-25000) ∨
    (60000-x.a)^2+(60000-y.a)^2+(50000-z.a)^2 ≤ 50000^2 ∨
    (T ≤ 50000^2 ∧ max ((x.a-25000)^2) ((x.b-25000)^2) +
      (25000+y.b)^2+(25000+z.b)^2 ≤ 50000^2) ∨
    (50000-x.a)^2+(max 0 (y.b-17500))^2 ≤ 20700^2)

def check : ℕ → Range3 → Range3 → Range3 → Bool
  | 0,x,y,z => done x y z
  | n+1,x,y,z => done x y z ||
    if n % 3 = 2 then check n x.left y z && check n x.right y z
    else if n % 3 = 1 then check n x y.left z && check n x y.right z
    else check n x y z.left && check n x y z.right

/-- These are projections in units of 1/100000. -/
def full : Range3 := ⟨0,40000⟩

set_option maxHeartbeats 3200000 in
-- Check all 377 nodes of the coordinate subdivision.
theorem verified : check 36 full full full := by decide +kernel

variable {X Y Z : ℝ} {x y z : Range3}

def Holds (r : Range3) (t : ℝ) : Prop := (r.a : ℝ) ≤ t ∧ t ≤ r.b

theorem Holds.split (h : Holds x X) : Holds x.left X ∨ Holds x.right X := by
  rcases le_total X (((x.a+x.b)/2 : ℤ) : ℝ) with e | e
  · exact .inl ⟨h.1,e⟩
  · exact .inr ⟨e,h.2⟩

structure Region (X Y Z : ℝ) : Prop where
  hx : X ≤ 40000
  hy : 0 ≤ Y
  hz : 0 ≤ Z
  hyx : Y ≤ X
  hzx : Z ≤ X
  faceY : 100000 * Y < X^2+Y^2+Z^2
  faceZ : 100000 * Z < X^2+Y^2+Z^2
  edge : 100000 * (X+Z-25000) < X^2+Y^2+Z^2
  mark : 50000^2 < (60000-X)^2+(60000-Y)^2+(50000-Z)^2

def Enough (X Y Z : ℝ) :=
  (X^2+Y^2+Z^2 ≤ 50000^2 ∧ (X-25000)^2+(25000+Y)^2+(25000+Z)^2 ≤ 50000^2) ∨
  (50000-X)^2+(max 0 (Y-17500))^2 ≤ 20700^2

private theorem leaf (hx : Holds x X) (hy : Holds y Y) (hz : Holds z Z)
    (h : Region X Y Z) (hd : done x y z) : Enough X Y Z := by
  have T := add_le_add (add_le_add (pow_le_pow_left₀ (h.hy.trans h.hyx) hx.2 2)
    (pow_le_pow_left₀ h.hy hy.2 2)) (pow_le_pow_left₀ h.hz hz.2 2)
  have neg {p : ℝ} {r : Range3} (hr : Holds r p) (t : ℝ) (ht : p ≤ t) :
      (t-p)^2 ≤ (t-r.a)^2 := pow_le_pow_left₀ (sub_nonneg.mpr ht) (sub_le_sub_left hr.1 _) _
  have shift {p : ℝ} {r : Range3} (hr : Holds r p) (hp : 0 ≤ p) :
      (25000+p)^2 ≤ (25000+(r.b : ℝ))^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith [hr.2]) _
  rcases of_decide_eq_true hd with a | a | a | a | a | a | ⟨a,b⟩ | a
  · exact absurd (hy.1.trans (h.hyx.trans hx.2)) (not_le.mpr (by exact_mod_cast a))
  · exact absurd (hz.1.trans (h.hzx.trans hx.2)) (not_le.mpr (by exact_mod_cast a))
  · have k := (Int.cast_le (R := ℝ)).mpr a
    push_cast at k
    exact absurd h.faceY (by linarith only [k,T,hy.1])
  · have k := (Int.cast_le (R := ℝ)).mpr a
    push_cast at k
    exact absurd h.faceZ (by linarith only [k,T,hz.1])
  · have k := (Int.cast_le (R := ℝ)).mpr a
    push_cast at k
    exact absurd h.edge (by linarith only [k,T,hx.1,hz.1])
  · have k := (Int.cast_le (R := ℝ)).mpr a
    push_cast at k
    exact absurd h.mark (not_lt.mpr ((add_le_add (add_le_add
      (neg hx 60000 (by linarith [h.hx])) (neg hy 60000 (by linarith [h.hyx,h.hx])))
      (neg hz 50000 (by linarith [h.hzx,h.hx]))).trans (by norm_num; exact k)))
  · left
    have k := (Int.cast_le (R := ℝ)).mpr b
    push_cast at k
    have bound : (X-25000)^2 ≤ max (((x.a : ℝ)-25000)^2) (((x.b : ℝ)-25000)^2) := by
      rcases le_total X 25000 with t | t
      · exact le_max_of_le_left (by linarith only [neg hx 25000 t])
      · exact le_max_of_le_right (pow_le_pow_left₀ (sub_nonneg.mpr t) (sub_le_sub hx.2 le_rfl) _)
    exact ⟨T.trans (by exact_mod_cast a), (add_le_add (add_le_add bound (shift hy h.hy))
      (shift hz h.hz)).trans (by norm_num; exact k)⟩
  · right
    have k := (Int.cast_le (R := ℝ)).mpr a
    push_cast at k
    exact (add_le_add (neg hx 50000 (by linarith [h.hx])) (pow_le_pow_left₀
      (le_max_left _ _) (max_le_max le_rfl (sub_le_sub hy.2 le_rfl)) 2)).trans
      (by norm_num; exact k)

theorem sound (h : Region X Y Z) (n : ℕ) (hc : check n x y z)
    (hx : Holds x X) (hy : Holds y Y) (hz : Holds z Z) : Enough X Y Z := by
  induction n generalizing x y z with
  | zero => exact leaf hx hy hz h hc
  | succ n ih =>
    rw [check, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact leaf hx hy hz h hc
    split_ifs at hc <;> rw [Bool.and_eq_true] at hc
    · exact hx.split.elim (fun e => ih hc.1 e hy hz) (fun e => ih hc.2 e hy hz)
    · exact hy.split.elim (fun e => ih hc.1 hx e hz) (fun e => ih hc.2 hx e hz)
    · exact hz.split.elim (ih hc.1 hx hy) (ih hc.2 hx hy)
end Inner

theorem inner_bound {x y z : ℝ} (hx : x ≤ 2 / 5) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hyx : y ≤ x) (hzx : z ≤ x)
    (hf : y < x ^ 2 + y ^ 2 + z ^ 2) (hg : z < x ^ 2 + y ^ 2 + z ^ 2)
    (he : x + z - 1 / 4 < x ^ 2 + y ^ 2 + z ^ 2)
    (hw : 1 / 4 < (3 / 5 - x) ^ 2 + (3 / 5 - y) ^ 2 + (1 / 2 - z) ^ 2) :
    (x ^ 2 + y ^ 2 + z ^ 2 ≤ 1 / 4 ∧ (x - 1 / 4) ^ 2 + (1 / 4 + y) ^ 2 + (1 / 4 + z) ^ 2 ≤ 1 / 4) ∨
    (1 / 2 - x) ^ 2 + (y - min y (7 / 40)) ^ 2 ≤ (207 / 1000 : ℝ) ^ 2 := by
  have hr : Inner.Region (100000 * x) (100000 * y) (100000 * z) := by
    constructor <;> linarith
  have h := Inner.sound hr _ Inner.verified
    (by norm_num [Inner.Holds,Inner.full]; constructor <;> linarith)
    (by norm_num [Inner.Holds,Inner.full]; constructor <;> linarith)
    (by norm_num [Inner.Holds,Inner.full]; constructor <;> linarith)
  rcases h with ⟨a,b⟩ | h
  · left
    constructor <;> linarith only [a,b]
  right
  rcases le_total y (7 / 40) with h₁ | h₁
  · rw [min_eq_left h₁]
    rw [max_eq_left (by linarith : 100000*y-17500 ≤ 0)] at h
    linarith only [h]
  · rw [min_eq_right h₁]
    rw [max_eq_right (by linarith : 0 ≤ 100000*y-17500)] at h
    linarith only [h]

end

end SquarePacking.CubePacking.Seventeen.FaceTest
