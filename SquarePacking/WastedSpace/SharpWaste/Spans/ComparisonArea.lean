module

public import SquarePacking.WastedSpace.SharpWaste.Spans.CompareLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrated area price of the comparison error

The interpolation term only needs the width to mass ratio. The
transverse averaging term costs the maximum live width.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

variable {ι : Type} {tile : ι → UnitSquare} {δ ρ η κ B H C : ℝ}
    {Q : Tube tile δ} {R : Work}

def areaError (Q : Tube tile δ) (R : Work) (C : ℝ) :=
  ∫ t in Icc R.first R.last, Q.width t * profileError Q R C t

theorem area_error (data : Q.Ready R ρ η κ B H)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (nc : 0 ≤ C)
    (grad : ∀ p, ‖fderiv ℝ (sectionAngle tile δ Q.d) p‖ ≤ gradDensity tile Q.d C p)
    {U : ℝ} (pu : 0 < U) (width : ∀ t ∈ Icc R.first R.last,
      Q.width t ≤ 3 * U ∧ Q.width t ≤ 3 * Q.M) :
    areaError Q R C ≤ (6 * U + 3) * C * Q.budget := by
  have cr := row_cont data.toBasic C
  have cp := continuous_patch_error data hd hp
  have cw : Continuous Q.width :=
    (Q.F.continuous_trajectory Q.b).sub (Q.F.continuous_trajectory Q.a)
  have ci : Continuous (fun t => Q.width t * profileError Q R C t) :=
    cw.mul ((continuous_const.mul cr).add cp)
  have a : Continuous (fun t => 6 * U * rowCost Q C t) := continuous_const.mul cr
  have b : Continuous (fun t => 3 * (Q.M * patchError Q R t)) :=
    continuous_const.mul (continuous_const.mul cp)
  refine (setIntegral_mono_on ci.integrableOn_Icc
    (a.integrableOn_Icc.add b.integrableOn_Icc) measurableSet_Icc ?_).trans ?_
  · intro t ht
    simp only [Pi.add_apply,profileError]
    obtain ⟨l,r⟩ := width t ht
    linarith only [mul_le_mul_of_nonneg_right l (row_nn Q nc t),
      mul_le_mul_of_nonneg_right r (show 0 ≤ patchError Q R t from abs_nonneg _)]
  simp only [Pi.add_apply]
  rw [integral_add a.integrableOn_Icc b.integrableOn_Icc,integral_const_mul,integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left (row_total data nc) pu.le,
    patch_total data hd hp hs nc grad]

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z}

theorem short_width (f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z)
    (sg : γ ≤ 1 / 10) (i : ↥f.chosen) (t : ℝ) (ht : t ∈ Icc (f.short i).l (f.short i).r) :
    (f.short i).width t ≤ 3 * U ∧ (f.short i).width t ≤ 3 * (f.short i).M := by
  obtain ⟨_,_,a⟩ := f.launch i
  have live := f.schedule.data.active _ (f.sub i.property)
  rw [a.start,a.stop] at ht
  have u := (f.schedule.fit.width live ht).2
  have hw := a.widths t ht
  have w := a.mass
  obtain ⟨_,b⟩ := a.scaled
  have nn := sub_nonneg.mpr b.order
  constructor
  · rw [Tube.width,(a.walls t).1,(a.walls t).2]
    exact u
  linarith only [hw,w,nn,mul_le_mul_of_nonneg_right sg nn]

theorem short_area (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (pu : 0 < U) (sg : γ ≤ 1 / 10) (nc : 0 ≤ C)
    (grad : ∀ d p, ‖fderiv ℝ (sectionAngle P.pinwheelCompletion δ d) p‖ ≤
      gradDensity P.pinwheelCompletion d C p)
    {R : ↥f.chosen → Work}
    (ready : ∀ i, ∃ B H, (f.short i).Ready (R i) ρ η κ B H) :
    (∑ i, areaError (f.short i) (R i) C) ≤
      (6 * U + 3) * C * ((diskArea 200).toReal * P.waste) := by
  have hd := P.pinwheelCompletion_disjoint hl hl
  have par : Parallel f.short := by
    intro i j eq p a b
    exact Sum.inr.inj (f.parallel (.inr i) (.inr j) eq p a b)
  have total := sum_budgets (S := Finset.univ) hl par (fun i _ => f.axis (.inr i))
    (fun i _ => by obtain ⟨_,_,a⟩ := ready i; exact a.toBasic)
  apply le_trans _ (mul_le_mul_of_nonneg_left total (by positivity : 0 ≤ (6 * U + 3) * C))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨_,_,a⟩ := ready i
  exact area_error a hd hp hs nc (grad _) pu (fun t ht => short_width f sg i t (extends_time a ht))

end SquarePacking.WastedSpace.SharpWaste.Spans
