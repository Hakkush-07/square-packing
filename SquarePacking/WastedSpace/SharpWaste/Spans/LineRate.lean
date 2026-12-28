module

public import SquarePacking.WastedSpace.SharpWaste.Spans.LineCuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Variation and maximum of a signed straight section

The same integrable rate controls the two sign masks. Its line
integral also bounds the amplitude by comparison with the exterior.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging
open scoped Interval

def traceLine {ι : Type} (tile : ι → UnitSquare) (δ : ℝ) (d : TransportDirection)
    (y t : ℝ) := signedField tile δ (d.physical (y,t))

structure RegularLine (f g : ℝ → ℝ) (T L : ℝ) : Prop where
  cont : Continuous f
  rate : Continuous g
  int : Integrable g
  nn : ∀ t, 0 ≤ g t
  bound : (∫ t, g t) ≤ T
  outside : ∀ t, t ≤ -1 ∨ L + 1 ≤ t → f t = 0
  step : ∀ x y, |f x - f y| ≤ ∫ t in uIcc x y, g t

theorem RegularLine.max_bound {f g : ℝ → ℝ} {T L : ℝ}
    (data : RegularLine f g T L) (t : ℝ) : |f t| ≤ T := by
  have h := data.step t (-1)
  rw [data.outside _ (.inl le_rfl),sub_zero] at h
  exact h.trans ((setIntegral_le_integral data.int (ae_of_all _ data.nn)).trans data.bound)

theorem trace_step {ι : Type} {tile : ι → UnitSquare} {δ C : ℝ}
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (d : TransportDirection)
    (bound : ∀ p, ‖fderiv ℝ (sectionAngle tile δ (across d)) p‖ ≤
      gradDensity tile (across d) C p) (a x y : ℝ) :
    |traceLine tile δ d a x - traceLine tile δ d a y| ≤
      ∫ t in uIcc x y, C * windowDensity tile (d.physical (a,t)) := by
  let f := sectionAngle tile δ (across d)
  have cf : ContDiff ℝ 1 f := sectionAngle_smooth hd hp (across d)
  have id (t) : (across d).physical (t,a) = d.physical (a,t) := by cases d <;> rfl
  have eq : |traceLine tile δ d a x - traceLine tile δ d a y| = |f (x,a) - f (y,a)| := by
    unfold f traceLine sectionAngle
    rw [id,id,← mul_sub,abs_mul,show |-(across d).sign| = 1 by
      cases d <;> norm_num [across,TransportDirection.sign],one_mul]
  rw [eq]
  have jump : |f (x,a) - f (y,a)| ≤ ∫ t in uIcc x y, |transverseDerivative f (t,a)| := by
    rcases le_total x y with h | h
    · rw [uIcc_of_le h,abs_sub_comm]
      exact section_variation cf a (right_mem_Icc.mpr h)
    rw [uIcc_of_ge h]
    exact section_variation cf a (right_mem_Icc.mpr h)
  have ci : Continuous (fun t => |transverseDerivative f (t,a)|) :=
    ((continuous_transverseDerivative cf).comp (continuous_id'.prodMk continuous_const)).abs
  have cj : Continuous (fun t => C * windowDensity tile (d.physical (a,t))) :=
    (continuous_density tile d C).comp (continuous_const.prodMk continuous_id')
  apply jump.trans
  apply integral_mono ci.integrableOn_Icc cj.integrableOn_Icc
  intro t
  have h := (fderiv ℝ f (t,a)).le_opNorm (1,0)
  rw [show ‖((1,0) : Point)‖ = 1 by simp,mul_one,Real.norm_eq_abs] at h
  have b := bound (t,a)
  rw [gradDensity,id] at b
  exact h.trans b

theorem regular_sections_on {M q : ℝ} (pm : 0 < M) (pq : 0 < q) :
    ∃ T > (0 : ℝ), ∀ {n : ℕ} {x δ L : ℝ}, 0 < x → 0 ≤ L →
      ∀ P : Packing (Fin n) L L, P.waste ≤ M * L / x ^ 12 →
      0 < δ → δ ≤ Real.pi / 8 → ∀ d : TransportDirection,
      ∃ X : Set ℝ, volume X ≤ ENNReal.ofReal (q * L) ∧ ∀ y ∉ X, ∃ g,
        RegularLine (traceLine P.pinwheelCompletion δ d y) g (T / x ^ 12) L := by
  obtain ⟨C,pc,grad⟩ := directional_gradients
  let A := (diskArea 200).toReal
  let T := (C * A * M + 1) / q
  have na : 0 ≤ A := ENNReal.toReal_nonneg
  have pt : 0 < T := by unfold T; positivity
  refine ⟨T,pt,?_⟩
  intro n x δ L px hl P low hp hs d
  let tile := P.pinwheelCompletion
  have hd := P.pinwheelCompletion_disjoint hl hl
  obtain ⟨iw,mass⟩ := window_density_mass P hl
  have cw : Continuous (fun z => C * windowDensity tile z) :=
    continuous_const.mul (continuous_hole_charge _ 200)
  have nw (z) : 0 ≤ C * windowDensity tile z := mul_nonneg pc.le ENNReal.toReal_nonneg
  have total : (∫ z, C * windowDensity tile z) ≤ q * L * (T / x ^ 12) := by
    rw [integral_const_mul,mass]
    have eq : q * L * (T / x ^ 12) = (C * A * M + 1) * L / x ^ 12 := by
      unfold T
      field_simp
    rw [eq]
    change C * (A * _) ≤ _
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left low na) pc.le).trans
    rw [← mul_div_assoc,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [hl]
  obtain ⟨X,_,cost,good⟩ := line_cuts cw nw (iw.const_mul C) (by positivity) total d
  refine ⟨X,cost,?_⟩
  intro y hy
  obtain ⟨ig,bd,_⟩ := good y hy
  have c := d.physical.continuous.comp ((continuous_const (y := y)).prodMk continuous_id')
  exact ⟨_,⟨(contDiff_signedField tile hd hp).continuous.comp c,cw.comp c,ig,
    fun _ => nw _,bd,fun t out => congrArg Complex.re (cap_outside (P := P) hl hp hs d out y),
    trace_step hd hp d (grad _ hd hp hs _) y⟩⟩

theorem regular_sections {M q : ℝ} (pm : 0 < M) (pq : 0 < q) :
    ∃ T > (0 : ℝ), ∀ {n : ℕ} {x δ : ℝ}, 0 < x →
      ∀ P : Packing (Fin n) (x ^ 30) (x ^ 30), P.waste ≤ M * x ^ 18 →
      0 < δ → δ ≤ Real.pi / 8 → ∀ d : TransportDirection,
      ∃ X : Set ℝ, volume X ≤ ENNReal.ofReal (q * x ^ 30) ∧ ∀ y ∉ X, ∃ g,
        RegularLine (traceLine P.pinwheelCompletion δ d y) g (T / x ^ 12) (x ^ 30) := by
  obtain ⟨T,pt,get⟩ := regular_sections_on pm pq
  refine ⟨T,pt,?_⟩
  intro n x δ px P low
  exact get px (by positivity) P (low.trans_eq (by field_simp))

end SquarePacking.WastedSpace.SharpWaste.Spans
