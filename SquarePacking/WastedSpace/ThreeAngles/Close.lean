module

public import SquarePacking.WastedSpace.ThreeAngles.Train
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Upright columns on entering and leaving a reset -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.ThreeAngles

open Staircase
open FourAngles (eta xi repeats budget remaining)

open FourAngles (capSlots cap_fits cap_size intercept steep eta_pos resetWidth msub)

variable {F : Layout} {W H v : ℝ}

theorem upright (F : Layout) : 0 ∈ (angles F : Set ℝ) := by simp [angles]

/-- Scale the existing triangular sum by 2/3 and reserve one more slot
of vertical clearance per column for rounding. -/
theorem cap_line (F : Layout) (hv : v ∈ Icc (eta F.pos) (2 * eta F.pos))
    {i : ℕ} (hi : i < capSlots F.pos) :
    let x := (F.pos.m : ℝ) - 2 - capSlots F.pos + i
    (evenCut F hv (le_refl (repeats F.pos))).F (x+1) +
      (2/3 * intercept F.pos - 1 + 2/3*steep F.pos*i) + 1 ≤ F.pos.s*x := by
  intro x
  let g := FourAngles.evenCut F.scale hv (le_refl (repeats F.pos))
  have a : F.pos.s*(x+1)-g.V (x+1)+(intercept F.pos + steep F.pos*i)+1 ≤ F.pos.s*x :=
    FourAngles.cap_line F.scale hv hi
  change F.pos.s*(x+1) - 2/3*g.V (x+1) + _ + _ ≤ _
  linarith only [a,F.pos.shi,F.pos.psmall]

theorem close_cap (hv : v ∈ Icc (eta F.pos) (2 * eta F.pos))
    (vhi : v ≤ eta F.pos + 5 * F.pos.p) (w : W ∈ window F 0)
    (height : (F.pos.m : ℝ) ≤ H) {cost : ℝ} (tail : Fills F W H 0 cost) :
    Above F W H (evenCut F hv (le_refl (repeats F.pos))) v
      (10 * F.pos.m * eta F.pos ^ 2 + cost) := by
  let g := evenCut F hv (le_refl (repeats F.pos))
  let R := remaining F.neg.t W H g.F
  let U := {z : Point | z ∈ R ∧ z.2 < F.pos.s*z.1}
  have bottom := FourAngles.stack_sum_for (upright F) U ((F.pos.m : ℝ)-2-capSlots F.pos)
    (2/3*intercept F.pos-1) (2/3*steep F.pos) (capSlots F.pos)
  have fill : Fits (angles F : Set ℝ) U (F.pos.m*(2/3*v)/2 - 10*F.pos.m*eta F.pos^2) := by
    apply Fits.lower (bottom _)
    · linarith only [FourAngles.cap_count F.pos F.scale vhi,cap_size F.pos,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) F.pos.m) (sq_nonneg (eta F.pos))]
    intro i hi
    let x := (F.pos.m : ℝ) - 2 - capSlots F.pos + i
    apply FourAngles.rounded_stack_for (upright F) x (g.F (x+1))
    intro z a b c d
    have e : 0 ≤ x := by unfold x; linarith [cap_fits F.pos,Nat.cast_nonneg (α := ℝ) i]
    have k : x+1 ≤ (F.pos.m : ℝ)-2 := by
      have r : (i : ℝ)+1 ≤ capSlots F.pos := by exact_mod_cast hi
      unfold x
      linarith
    have y := (g.F_range (by linarith : 0 ≤ x+1)).1.trans_lt c
    have top : z.2 < F.pos.s*x := d.trans_le (cap_line F hv hi)
    have small : F.pos.s*x ≤ x := mul_le_of_le_one_left e
      (by linarith [F.pos.shi,F.pos.psmall])
    have lo := (window_bounds (by norm_num : (0 : ℝ) ∈ Icc 0 2) w).1
    exact ⟨⟨e.trans_lt a,by linarith [mul_pos F.neg.ht y],
      (g.bounds b.le).1.trans_lt c, by linarith⟩,top.trans (mul_lt_mul_of_pos_left a F.pos.sp)⟩
  have sub : ∀ z ∈ remaining F.neg.t W H ((F.pos.s-F.pos.t*0) * ·), z ∈ R := by
    rintro z ⟨a,b,c,d⟩
    simp only [mul_zero, sub_zero] at c
    exact ⟨a,b,(g.F_range a.le).2.trans_lt c,d⟩
  unfold Above
  unfold Fills at tail
  have t := fill.add (T := R) tail (fun _ hz => hz.1) sub (by
    rintro z a ⟨_,_,b,_⟩
    simp only [mul_zero,sub_zero] at b
    exact b.not_ge a.2.le)
  exact t.lower (by linarith only [FourAngles.cap F.pos.m F.neg.t F.pos.s W H (2/3*v)])

theorem enter (hv : v ∈ Icc (eta F.pos) (2 * eta F.pos))
    (w : W ∈ window F (2 / 3 * v)) (height : 2 * F.pos.m ≤ H) :
    ∃ d ∈ Icc 0 (F.pos.m : ℝ), ∃ B ∈ band F (resetWidth F.pos), ∀ cost,
      Above F B (H-d) (evenCut F hv (Nat.zero_le _)) v cost →
      Fills F W H (2/3*v) (40*F.pos.m*xi F.pos + cost) := by
  have lo := w.1
  have hi : W ≤ resetWidth F.pos := by
    have b := w.2
    unfold target at b
    unfold resetWidth
    linarith only [b,F.scale.px,F.tp,F.pos.pp,mul_le_mul_of_nonneg_left hv.2 F.pos.pnn,
      mul_le_mul_of_nonneg_left F.scale.tiny F.pos.pnn]
  unfold target at lo
  let n := ⌈(resetWidth F.pos - W)/F.neg.t⌉₊
  let d := (n : ℝ) + 3*F.pos.p
  have a : resetWidth F.pos - W ≤ n*F.neg.t := (div_le_iff₀ F.neg.ht).mp (Nat.le_ceil _)
  have b : ((n : ℝ)-1)*F.neg.t < resetWidth F.pos - W :=
    (lt_div_iff₀ F.neg.ht).mp (sub_lt_iff_lt_add.mpr
      (Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hi) F.neg.ht.le)))
  have p : 0 ≤ d := by unfold d; linarith [Nat.cast_nonneg (α := ℝ) n,F.pos.pp]
  have out : W + F.neg.t*d ∈ band F (resetWidth F.pos) := by
    unfold d
    constructor <;> linarith only [a,b,F.neg.ht,mul_nonneg F.neg.ht.le F.pos.pnn,
      mul_le_mul_of_nonneg_left F.pos.psmall F.neg.ht.le]
  have top : W + F.neg.t*d ≤ F.pos.m := by
    have l := out.2
    unfold resetWidth at l
    linarith only [l,F.scale.xs,F.small]
  have nd : (n : ℝ) ≤ d := by unfold d; linarith [F.pos.pp]
  have sm : F.neg.t*d ≤ 12*xi F.pos := by
    have r := out.2
    unfold resetWidth at r
    linarith only [r,lo,F.scale.px,F.tp,F.neg.ht,
      mul_nonneg F.pos.pnn ((eta_pos F.pos).le.trans hv.1)]
  have dm : d ≤ F.pos.m := by
    apply le_of_mul_le_mul_left _ F.neg.ht
    linarith only [sm,F.scale.xs,F.tm]
  refine ⟨d,⟨p,dm⟩,_,out,?_⟩
  intro cost tail
  let g := evenCut F hv (Nat.zero_le _)
  let s := F.pos.s-F.pos.t*(2/3*v)
  have sr : s ∈ Icc 0 F.pos.s := (F.slopes
    (show 2/3*v ∈ Icc (0 : ℝ) 2 from
      ⟨by linarith [hv.1,eta_pos F.pos],by linarith [hv.2,F.scale.tiny]⟩)).1
  have line (x : ℝ) (xp : 0 ≤ x) : s*x ≤ g.F x := by
    have e : FourAngles.clip F.pos x ≤ F.pos.t*x :=
      min_le_of_right_le (max_le (mul_nonneg F.pos.ht.le xp) le_rfl)
    change (F.pos.s-F.pos.t*(2/3*v))*x ≤ F.pos.s*x-2/3*FourAngles.shape F.pos v 0 0 x
    simp only [FourAngles.shape,Nat.cast_zero,add_zero,zero_mul,sub_zero]
    linarith only [mul_le_mul_of_nonneg_left e ((eta_pos F.pos).le.trans hv.1)]
  let R := remaining F.neg.t W H (s * ·)
  let U := {z : Point | z ∈ R ∧ z.2 < d + g.F z.1}
  have cols : Fits (angles F : Set ℝ) U (((F.pos.m : ℝ)-2)*n) := by
    have e := FourAngles.stack_sum_for (upright F) U 0 n 0 (F.pos.m-2)
    simp only [zero_add,zero_mul,add_zero,div_eq_mul_inv,msub] at e
    apply e
    intro i hI
    have i' : (i : ℝ) + 1 ≤ F.pos.m - 2 := by rw [← msub]; exact_mod_cast hI
    apply FourAngles.stack_for (upright F) i (s*(i+1)) n
    intro z x X y Y
    have xp := (Nat.cast_nonneg _).trans_lt x
    have yp := (mul_nonneg sr.1 (show 0 ≤ (i : ℝ)+1 by positivity)).trans_lt y
    have e := mul_le_mul_of_nonneg_left X.le sr.1
    have u : s*((i : ℝ)+1) ≤ F.pos.m := by
      linarith [mul_le_of_le_one_left (show 0 ≤ (i : ℝ)+1 by positivity)
        (show s ≤ 1 by linarith [sr.2,F.pos.shi,F.pos.psmall])]
    have size := (window_bounds (by
      constructor <;> linarith [hv.1,hv.2,eta_pos F.pos,F.scale.tiny]) w).1
    refine ⟨⟨xp,by linarith only [X,i',size,mul_pos F.neg.ht yp],e.trans_lt y,by linarith⟩,?_⟩
    unfold d
    linarith only [Y,line _ xp.le,mul_le_mul_of_nonneg_left x.le sr.1,sr.2,F.pos.shi,F.pos.pp]
  let T := {z : Point | z ∈ R ∧ d + g.F z.1 < z.2}
  have t : Fits (angles F : Set ℝ) T
    (budget F.pos.m F.neg.t F.pos.s (W+F.neg.t*d) (H-d) (2/3*v) - cost) := by
    unfold Above at tail
    apply tail.move 0 d
    rintro z ⟨x,X,y,Y⟩
    change g.F z.1 < z.2 at y
    simp only [T,mem_ofPred_eq,zero_add]
    exact ⟨⟨x,by linarith,by linarith [line _ x.le],by linarith⟩,by linarith⟩
  have join := cols.add (T := R) t (fun _ hz => hz.1) (fun _ hz => hz.1)
    (fun _ x y => x.2.not_ge y.2.le)
  have bound : d ≤ 12*F.pos.m*xi F.pos := by
    linarith only [mul_le_mul_of_nonneg_left sm (Nat.cast_nonneg (α := ℝ) F.pos.m),
      congrArg (fun z => z*d) F.tm,p]
  have loss : W*d + F.neg.t*d^2/2 - ((F.pos.m : ℝ)-2)*n ≤ 40*F.pos.m*xi F.pos := by
    have e : d - n = 3*F.pos.p := by unfold d; ring
    linarith only [mul_le_mul_of_nonneg_right top p,mul_nonneg F.neg.ht.le (sq_nonneg d),
      congrArg (fun z => (F.pos.m : ℝ)*z) e,bound,nd,
      mul_le_mul_of_nonneg_left F.scale.px (Nat.cast_nonneg (α := ℝ) F.pos.m),F.scale.mass]
  unfold Fills
  apply join.lower
  linarith only [loss,FourAngles.entry F.pos.m F.neg.t F.pos.s W H (2/3*v) d n]

end SquarePacking.WastedSpace.ThreeAngles
