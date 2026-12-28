module

public import SquarePacking.WastedSpace.SharpWaste.Typical.Accuracy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A principal interval on typical rows and columns

The side L is k + r, with r fixed in (0,1). In the units x = L^(1/30),
the block has height a/x^12 and length asymptotic to 2(1-r)x^24/a².
The exceptional set is measured in transversal width. Each line can
have its own interval. Nothing here assumes existence of sharp packings
with three orientations or restricts how adjacent intervals move.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace SquarePacking.WastedSpace

open SharpWaste SharpWaste.Spans SharpWaste.Typical FourAngles

/-- For sufficiently small excess waste, almost every row and almost every
column admits one interval of the predicted length. The squared error is
integrated over the whole line, with raw inclinations zero off tile interiors.
The same interval works for the smoothed magnitude. -/
theorem SharpWaste.Typical.intervals_with {extra : Additional} {r ε : ℝ} (hr : 0 < r)
    (hu : r < 1) (pe : 0 < ε)
    (setup : SpanFamilies r (together (coefficientAt r + 1) (Real.sqrt (2 * optimizer r) / 2)
      (2 * Real.sqrt (2 * optimizer r)) (2 * optimizer r) extra)) :
    ∃ σ > (0 : ℝ), σ ≤ ε ∧ ∀ᶠ k : ℕ in atTop,
      let L := (k : ℝ) + r
      let x := rootScale L
      let a := optimizer r
      ∀ {n : ℕ} (P : Packing (Fin n) L L), P.UsesAtMost 3 →
        P.waste ≤ (coefficientAt r + σ) * L ^ (3 / 5 : ℝ) →
        ∃ δ, 0 < δ ∧ δ ≤ Real.pi / 8 ∧
          (∃ z : Fin n, let d := (P.tile z).inclination * L ^ (1 / 5 : ℝ)
           d ∈ Icc (Real.sqrt (2 * a) / 2) (2 * Real.sqrt (2 * a)) ∧
           ThreeAngles.HighAt P (2 * a) d ∧
           ∃ ζ ∈ Ioc 0 ε, ∃ u v τ : ℝ, u ≤ a ∧
             Bundle extra P δ σ r ζ d (fun j _ _ _ bill =>
            Lines P.pinwheelCompletion δ j x a r u v τ (ε / 5) bill)) ∧
          ∀ j : TransportDirection,
        ∃ X : Set ℝ, MeasurableSet X ∧ volume X ≤ ENNReal.ofReal (ε * L) ∧
          ∀ y ∈ Icc 0 L, y ∉ X →
            Matches (fun t => raw P.tile (j.physical (y,t)))
              (fun t => magnitude P.pinwheelCompletion δ j (y,t)) x a (2 * (1 - r)) ε := by
  have pa := optimizer_pos hu
  let q := ε / 5
  have pq : 0 < q := by unfold q; positivity
  have hm : 1 ≤ coefficientAt r + 1 := le_add_of_nonneg_left
    (mul_nonneg (by norm_num) pa.le)
  obtain ⟨v,pv,small,fine,len,adjust⟩ := accuracy pa pe hu
  obtain ⟨T,η,pt,ph,regular⟩ := sections hm pq pv
  obtain ⟨u,τ,pu,pτ,tiny,gap,room,fee⟩ := adjust T pt
  obtain ⟨σ,ps,one,le,boards⟩ := principal_profiles_with hr hu pu pv pτ pq (lt_min ph pe)
    (by linarith only [tiny,pu]) gap setup
  refine ⟨σ,ps,le.trans (min_le_right ..),?_⟩
  have grow := root_grows hr
  have size : Tendsto (fun k : ℕ => (k : ℝ) + r) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right hr.le) tendsto_natCast_atTop_atTop
  filter_upwards [boards,grow.eventually (regular pτ),grow.eventually (eventually_ge_atTop 1),
    size.eventually (eventually_ge_atTop 1)] with k board reg hx large
  intro L x a n P three low
  obtain ⟨side,scale,_,_⟩ := root_laws large
  have w : P.waste ≤ (coefficientAt r + 1) * x ^ 18 := by
    rw [← show L ^ (3 / 5 : ℝ) = x ^ 18 from scale]
    exact low.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl one)
      (Real.rpow_nonneg (zero_le_one.trans large) _))
  obtain ⟨δ,hp,hs,smallSep,z,hd,high,ζ,hζ,info⟩ := board P three low
  refine ⟨δ,hp,hs,⟨z,hd,high,ζ,⟨hζ.1,hζ.2.trans (min_le_right ..)⟩,u,v,τ,
    by linarith only [tiny,pu],info⟩,?_⟩
  have sep : Separated P.pinwheelCompletion δ x (optimizer r) u η := by
    intro i
    obtain ⟨c,lo⟩ := smallSep i
    exact ⟨c,lo.imp_left fun t => t.trans
      (div_le_div_of_nonneg_right (min_le_left ..) (by positivity))⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,lines⟩ := info.budget
  intro j
  obtain ⟨c,_,_,_,_,X,cx,good⟩ := lines j
  obtain ⟨Y,cy,get⟩ := reg side P w hp hs sep j
  refine ⟨toMeasurable volume (X ∪ Y),measurableSet_toMeasurable ..,?_,?_⟩
  · rw [measure_toMeasurable]
    refine (measure_union_le _ _).trans ((add_le_add cx cy).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change 2 * q * x ^ 30 + 3 * q * x ^ 30 ≤ ε * L
    rw [show L = x ^ 30 from side]
    unfold q
    ring_nf
    exact le_rfl
  intro y hy out
  have ok : y ∉ X ∪ Y := fun e => out (subset_toMeasurable _ _ e)
  have onBoard : y ∈ Icc 0 (x ^ 30) := by rwa [← show L = x ^ 30 from side]
  exact (get y (fun e => ok (.inr e))).matches pa pt pu pv ph pτ hr hu hx tiny room fee
    small fine len (good y onBoard (fun e => ok (.inl e)))

/-- Principal intervals for the raw and smoothed inclinations. -/
theorem three_orientation_principal_intervals {r ε : ℝ} (hr : 0 < r)
    (hu : r < 1) (pe : 0 < ε) :
    ∃ σ > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      let L := (k : ℝ) + r
      let x := rootScale L
      let a := optimizer r
      ∀ {n : ℕ} (P : Packing (Fin n) L L), P.UsesAtMost 3 →
        P.waste ≤ (coefficientAt r + σ) * L ^ (3 / 5 : ℝ) →
        ∃ δ, 0 < δ ∧ δ ≤ Real.pi / 8 ∧ ∀ j : TransportDirection,
        ∃ X : Set ℝ, MeasurableSet X ∧ volume X ≤ ENNReal.ofReal (ε * L) ∧
          ∀ y ∈ Icc 0 L, y ∉ X →
            Matches (fun t => raw P.tile (j.physical (y,t)))
              (fun t => magnitude P.pinwheelCompletion δ j (y,t)) x a (2 * (1 - r)) ε := by
  have pa := optimizer_pos hu
  have hm : 1 ≤ coefficientAt r + 1 :=
    le_add_of_nonneg_left (mul_nonneg (by norm_num) pa.le)
  obtain ⟨σ,ps,_,boards⟩ :=
    SharpWaste.Typical.intervals_with hr hu pe (plain_families hr hu hm (by positivity))
  refine ⟨σ,ps,?_⟩
  filter_upwards [boards] with k board
  intro L x a n P three low
  obtain ⟨δ,hp,hs,_,fits⟩ := board P three low
  exact ⟨δ,hp,hs,fits⟩

end SquarePacking.WastedSpace
